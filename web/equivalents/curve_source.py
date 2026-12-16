"""Schnorr verification on the two published wide prime-field domains."""

from hashlib import sha256

from curves.curve_registry import REGISTRY, P521, SECP256K1

from operations import BOOL, choose, digest, equal, join, negate, pad_le, slice_bits
from source import literal, number, type_name, uint


def descriptor(selection):
    if selection[0] == "EXPLICIT":
        return b"".join(bytes.fromhex(v[2:]) for v in selection[1:])
    assert selection == ["P-521"]
    return REGISTRY[P521][1:]


def check_k1(selection):
    assert descriptor(selection) == REGISTRY[SECP256K1][1:]


def prime_operand(p):
    bits = p.bit_length()
    gap = (1 << bits) - p
    if gap.bit_length() > 32:
        return number(p)
    subtract = "OP_1SUB" if gap == 1 else f"{number(gap)} OP_SUB"
    return f"OP_1 {number(bits)} OP_UPSHIFT {subtract}"


def wide_arithmetic(lib, width):
    ty = type_name(width)
    limbs = width // 2
    for op, jet in (("add", "add"), ("sub", "subtract")):
        fn = "wide_" + op
        lines = [f"fn {fn}(x: {ty}, y: {ty}) -> (bool, {ty}) {{"]
        for v in ("x", "y"):
            pattern = ", ".join(f"{v}{i}" for i in range(limbs))
            lines.append(f"    let [{pattern}]: [u16; {limbs}] = <{ty}>::into({v});")
        lines.append("    let carry: bool = false;")
        for i in reversed(range(limbs)):
            lines.append(f"    let (carry, z{i}): (bool, u16) = jet::full_{jet}_16(carry, x{i}, y{i});")
        result = ", ".join(f"z{i}" for i in range(limbs))
        lines += [f"    (carry, <[u16; {limbs}]>::into([{result}]))", "}"]
        lib.raw(fn, "", "\n".join(lines))
    lib.raw(
        "wide_less",
        "OP_BYTEREV OP_SWAP OP_BYTEREV OP_SWAP OP_LESSTHAN",
        f"fn wide_less(x: {ty}, y: {ty}) -> bool {{ let (borrow, _): (bool, {ty}) = wide_sub(x, y); borrow }}",
    )


def bit_fold(lib, name, step, width, acc_width):
    """Iterate a typed accumulator over a fixed byte string, MSB first."""
    acc = type_name(acc_width)
    nbits = width * 8
    gsr = (
        f"OP_SWAP OP_BYTEREV OP_SWAP\n{nbits} * [ OP_OVER {number(1 << (nbits - 1))} OP_AND "
        f"OP_0NOTEQUAL OP_SWAP @{step} OP_SWAP OP_2MUL OP_SWAP ] OP_NIP"
    )
    sim = f"""fn {name}_byte(byte: u8, acc: {acc}) -> {acc} {{
    let bits: [bool; 8] = <u8>::into(byte);
    array_fold::<{step}, 8>(bits, acc)
}}

fn {name}(scalar: {type_name(width)}, acc: {acc}) -> {acc} {{
    array_fold::<{name}_byte, {width}>(scalar, acc)
}}"""
    lib.raw(name, gsr, sim)


def modular_ops(lib, width, modulus, prefix):
    ty = type_name(width)
    mod = uint(modulus, width).name
    le = "OP_BYTEREV OP_SWAP OP_BYTEREV OP_SWAP"
    prime = prime_operand(modulus)
    reduced = f"{prime} OP_MOD {pad_le(width)} OP_BYTEREV"
    add, sub = prefix + "_add", prefix + "_sub"
    lib.raw(
        add,
        f"{le} OP_ADD {reduced}",
        f"""fn {add}(x: {ty}, y: {ty}) -> {ty} {{
    let (carry, sum): (bool, {ty}) = wide_add(x, y);
    let (borrow, reduced): (bool, {ty}) = wide_sub(sum, {mod});
    match carry {{ true => reduced, false => match borrow {{ true => sum, false => reduced, }}, }}
}}""",
    )
    lib.raw(
        sub,
        f"{le} OP_SWAP {prime} OP_ADD OP_SWAP OP_SUB {reduced}",
        f"""fn {sub}(x: {ty}, y: {ty}) -> {ty} {{
    let (borrow, diff): (bool, {ty}) = wide_sub(x, y);
    match borrow {{
        true => {{ let (_, reduced): (bool, {ty}) = wide_add(diff, {mod}); reduced }}
        false => diff,
    }}
}}""",
    )
    return add, sub


def field_ops(lib, width, p):
    wide_arithmetic(lib, width)
    modular_ops(lib, width, p, "field")
    ty = type_name(width)
    zero = uint(0, width).name
    state = f"({ty}, {ty})"
    lib.raw(
        "product_bit",
        "",
        """fn product_bit(bit: bool, state: STATE) -> STATE {
    let (x, acc): STATE = state;
    let twice: FIELD = field_add(acc, acc);
    (x, match bit { true => field_add(twice, x), false => twice, })
}""".replace("STATE", state).replace("FIELD", ty),
    )
    lib.raw(
        "product_byte",
        "",
        f"""fn product_byte(byte: u8, state: {state}) -> {state} {{
    let bits: [bool; 8] = <u8>::into(byte);
    array_fold::<product_bit, 8>(bits, state)
}}""",
    )
    lib.raw(
        "field_mul",
        f"OP_BYTEREV OP_SWAP OP_BYTEREV OP_MUL {prime_operand(p)} OP_MOD {pad_le(width)} OP_BYTEREV",
        f"""fn field_mul(x: {ty}, y: {ty}) -> {ty} {{
    let (_, product): {state} = array_fold::<product_byte, {width}>(y, (x, {zero}));
    product
}}""",
    )


def verify_curve(b, selection, public, signature, message):
    width = public.width
    wire = descriptor(selection)
    p, a, coefficient, gx, gy, n = (
        int.from_bytes(wire[i : i + width], "big") for i in range(0, len(wire), width)
    )
    # Only the fixed, published prime domains and committed x-only keys are
    # specialized here. Lift and validate that constant once at site build.
    px = int.from_bytes(public.data, "big")
    assert p % 4 == 3 and px < p and gy * gy % p == (gx**3 + a * gx + coefficient) % p
    rhs = (px**3 + a * px + coefficient) % p
    py = pow(rhs, (p + 1) // 4, p)
    assert py * py % p == rhs
    if py % 2:
        py = p - py
    lib = b.library
    field_ops(lib, width, p)
    zero, one = uint(0, width), uint(1, width)
    infinity = literal(zero.data + one.data + zero.data)

    def xyz(f, point):
        return [slice_bits(f, point, i * width * 8, width * 8, width) for i in range(3)]

    def arithmetic(f):
        return [lambda x, y, op=op: f.call("field_" + op, [x, y], width) for op in ("add", "sub", "mul")]

    def double(f, point):
        x, y, z = xyz(f, point)
        add, sub, mul = arithmetic(f)
        y2, z2, x2 = mul(y, y), mul(z, z), mul(x, x)
        s = mul(x, y2)
        s = add(s, s)
        s = add(s, s)
        m = add(add(add(x2, x2), x2), mul(uint(a, width), mul(z2, z2)))
        xx = sub(mul(m, m), add(s, s))
        yyyy = mul(y2, y2)
        for _ in range(3):
            yyyy = add(yyyy, yyyy)
        yy = sub(mul(m, sub(s, xx)), yyyy)
        zz = mul(add(y, y), z)
        return choose(f, equal(f, zz, zero), infinity, join(f, [xx, yy, zz]))

    lib.define("point_double", [("point", 3 * width)], double)

    def point_add(f, left, right):
        x1, y1, z1 = xyz(f, left)
        x2, y2, z2 = xyz(f, right)
        add, sub, mul = arithmetic(f)
        z1s, z2s = mul(z1, z1), mul(z2, z2)
        u1, u2 = mul(x1, z2s), mul(x2, z1s)
        s1, s2 = mul(y1, mul(z2, z2s)), mul(y2, mul(z1, z1s))
        h, r = sub(u2, u1), sub(s2, s1)
        h2 = mul(h, h)
        j, v = mul(h, h2), mul(u1, h2)
        x = sub(sub(mul(r, r), j), add(v, v))
        y = sub(mul(r, sub(v, x)), mul(s1, j))
        z = mul(mul(z1, z2), h)
        generic = join(f, [x, y, z])
        tangent = choose(f, equal(f, r, zero), f.call("point_double", [left], 3 * width), infinity)
        sum_ = choose(f, equal(f, h, zero), tangent, generic)
        return choose(f, equal(f, z1, zero), right, choose(f, equal(f, z2, zero), left, sum_))

    lib.define("point_add", [("left", 3 * width), ("right", 3 * width)], point_add)

    rx = slice_bits(b, signature, 0, width * 8, width)
    s = slice_bits(b, signature, width * 8, width * 8, width)
    b.require(b.call("wide_less", [rx, uint(p, width)], BOOL))
    b.require(b.call("wide_less", [s, uint(n, width)], BOOL))
    challenge = []
    for i in range((width + 31) // 32):
        tag = literal(
            sha256(b"BIP0340/challenge" if not i else b"RegisterScript/BIP340SCHNORR/expand").digest()
        )
        challenge.append(digest(b, [tag, tag, *([uint(i, 1)] if i else []), rx, public, message]))
    e = slice_bits(b, join(b, challenge), 0, width * 8, width)
    modular_ops(lib, width, n, "scalar")

    def reduce(f, bit, acc):
        twice = f.call("scalar_add", [acc, acc], width)
        return choose(f, bit, f.call("scalar_add", [twice, one], width), twice)

    lib.define("reduce_bit", [("bit", BOOL), ("acc", width)], reduce)
    bit_fold(lib, "reduce_challenge", "reduce_bit", width, width)
    # GSR reduces the complete unsigned challenge in one modular operation.
    # SimplicityHL processes the same scalar a bit at a time.
    lib.raw("challenge_scalar", f"OP_BYTEREV {prime_operand(n)} OP_MOD {pad_le(width)} OP_BYTEREV",
            f"fn challenge_scalar(raw: {type_name(width)}) -> {type_name(width)} {{ reduce_challenge(raw, {zero.name}) }}")
    e = b.call("challenge_scalar", [e], width)

    def multiple(scalar, x, y, name):
        point = literal(b"".join(v.to_bytes(width, "big") for v in (x, y, 1)))

        def step(f, bit, acc):
            twice = f.call("point_double", [acc], 3 * width)
            return choose(f, bit, f.call("point_add", [twice, point], 3 * width), twice)

        lib.define(name + "_bit", [("bit", BOOL), ("acc", 3 * width)], step)
        bit_fold(lib, name, name + "_bit", width, 3 * width)
        return b.call(name, [scalar, infinity], 3 * width)

    sg = multiple(s, gx, gy, "multiply_generator")
    ep = multiple(e, px, (-py) % p, "multiply_negative_key")
    x, y, z = xyz(b, b.call("point_add", [sg, ep], 3 * width))
    # Supplying the even affine nonce y avoids an inversion. The two
    # projective equalities and the canonical range bind the extra witness.
    ny = b.witness(width, "even_nonce_y")
    b.require(b.call("wide_less", [ny, uint(p, width)], BOOL))
    b.require(equal(b, slice_bits(b, ny, width * 8 - 1, 1, 1), uint(0, 1)))
    b.require(negate(b, equal(b, z, zero)))
    mul = arithmetic(b)[2]
    zz = mul(z, z)
    b.require(equal(b, x, mul(rx, zz)))
    b.require(equal(b, y, mul(ny, mul(zz, z))))
