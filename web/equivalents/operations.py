"""Byte, word and hash operations used by the published verifier programs."""

from itertools import groupby

from source import Body, WORDS, array_type, from_array, literal, number, push, to_array, type_name, uint

BOOL = "bool"
SHORT = "List<u8, 4>"  # the RING address is a nonnegative ScriptNum below 16381
OPTIONAL = "Option<Signature>"


def key(widths):
    parts = []
    for width, group in groupby(widths):
        size = len(list(group))
        word = {SHORT: "addr", "Ctx8": "ctx"}.get(width, str(width))
        parts.append(word + (f"x{size}" if size > 1 else ""))
    return "_".join(parts)


def raw_call(b, name, args, width, script, code):
    b.library.raw(name, script, code)
    return b.call(name, args, width)


def pad_le(n):
    return f"{push(bytes(n))} OP_CAT {number(n)} OP_LEFT"


def permute(b, name, args, bits, script):
    """A static wiring diagram. Bit zero is the MSB of the first byte."""
    n = len(bits) // 8
    if all(v.data is not None for v in args):
        result = 0
        for bit in bits:
            result <<= 1
            if bit is not None:
                arg, pos = bit
                result |= (args[arg].data[pos // 8] >> (7 - pos % 8)) & 1
        return uint(result, n)
    name += "_" + key(v.width for v in args)
    if name not in b.library.functions:
        out = []
        bits_needed = set()
        bytes_needed = set()
        for i in range(0, len(bits), 8):
            group = bits[i : i + 8]
            if not any(x is not None for x in group):
                out.append("0")
                continue
            full = group[0]
            if full and full[1] % 8 == 0 and group == [(full[0], full[1] + j) for j in range(8)]:
                loc = (full[0], full[1] // 8)
                bytes_needed.add(loc)
                out.append("b%d_%d" % loc)
                continue
            packed = []
            for bit in group:
                if bit is None:
                    packed.append("0")
                else:
                    a, pos = bit
                    bits_needed.add((a, pos))
                    bytes_needed.add((a, pos // 8))
                    packed.append(f"bit{a}_{pos}")
            out.append(f"<[u1; 8]>::into([{', '.join(packed)}])")
        params = ", ".join(f"x{i}: {type_name(v.width)}" for i, v in enumerate(args))
        lines = [f"fn {name}({params}) -> {type_name(n)} {{"]
        for i, v in enumerate(args):
            names = [f"b{i}_{j}" if (i, j) in bytes_needed else "_" for j in range(v.width)]
            lines.append(
                f"    let [{', '.join(names)}]: {array_type(v.width)} = {to_array(f'x{i}', v.width)};"
            )
        for a, byte in sorted({(a, p // 8) for a, p in bits_needed}):
            names = [f"bit{a}_{p}" if (a, p) in bits_needed else "_" for p in range(8 * byte, 8 * byte + 8)]
            lines.append(f"    let [{', '.join(names)}]: [u1; 8] = <u8>::into(b{a}_{byte});")
        lines.extend(["    " + from_array("[" + ", ".join(out) + "]", n), "}"])
        b.library.raw(name, script, "\n".join(lines))
    return b.call(name, args, n)


def slice_bits(b, value, offset, length, width):
    if offset + length > value.width * 8 or length > width * 8:
        raise ValueError(f"Invalid slice {offset}:{length} of {value.width} into {width}")
    if not offset and length == width * 8 == value.width * 8:
        return value
    first, skip = divmod(offset, 8)
    take = (skip + length + 7) // 8
    script = f"{number(first)} {number(take)} OP_SUBSTR"
    if skip or length % 8:
        shift = take * 8 - skip - length
        mask = ((1 << length) - 1).to_bytes((length + 7) // 8, "little")
        script += f" OP_BYTEREV {number(shift)} OP_DOWNSHIFT {push(mask)} OP_AND {pad_le(width)} OP_BYTEREV"
    elif take < width:
        script += f" {push(bytes(width - take))} OP_SWAP OP_CAT"
    return permute(
        b,
        f"bits_{offset}_{length}_to_{width}",
        [value],
        [None] * (8 * width - length) + [(0, p) for p in range(offset, offset + length)],
        script,
    )


def fit(b, value, width):
    bits = 8 * min(value.width, width)
    return slice_bits(b, value, value.width * 8 - bits, bits, width)


def join(b, values):
    values = [v for v in values if v.width]
    if not values:
        return literal(b"")
    if len(values) == 1:
        return values[0]
    return permute(
        b,
        "join",
        values,
        [(i, p) for i, v in enumerate(values) for p in range(8 * v.width)],
        " ".join(["OP_CAT"] * (len(values) - 1)),
    )


def reverse(b, v):
    return permute(
        b, "reverse", [v], [(0, i * 8 + j) for i in reversed(range(v.width)) for j in range(8)], "OP_BYTEREV"
    )


def bool_const(b, flag):
    return b.emit("flag", BOOL, [], "OP_TRUE" if flag else "OP_FALSE", str(flag).lower())


def equal(b, a, c):
    if a.width == OPTIONAL and c.data == b"":
        return b.emit("absent", BOOL, [a], "OP_0 OP_EQUAL", f"is_none::<Signature>({a.name})")
    if a.data is not None and c.data is not None:
        return bool_const(b, a.data == c.data)
    if a.width != c.width:
        return bool_const(b, False)
    if a.width in (1, 2, 4, 8, 32):
        return b.emit("equal", BOOL, [a, c], "OP_EQUAL", f"jet::eq_{a.width * 8}({a.name}, {c.name})")
    if a.width == BOOL:
        return b.emit(
            "same",
            BOOL,
            [a, c],
            "OP_EQUAL",
            f"match {a.name} {{ true => {c.name}, false => {negate(b, c).name}, }}",
        )

    def compare(f, x, y):
        half = min(32, 1 << ((x.width - 1).bit_length() - 1))
        tail = x.width - half
        left = equal(f, slice_bits(f, x, 0, 8 * half, half), slice_bits(f, y, 0, 8 * half, half))
        right = equal(
            f, slice_bits(f, x, 8 * half, 8 * tail, tail), slice_bits(f, y, 8 * half, 8 * tail, tail)
        )
        return both(f, left, right)

    name = f"equal_bytes_{a.width}"
    b.library.define(name, [("x", a.width), ("y", a.width)], compare)
    _, sim = b.library.functions[name]
    b.library.functions[name] = ("OP_EQUAL", sim)
    return b.call(name, [a, c], BOOL)


def negate(b, v):
    return b.emit("negated", BOOL, [v], "OP_NOT", f"match {v.name} {{ true => false, false => true, }}")


def both(b, a, c):
    return b.emit(
        "both", BOOL, [a, c], "OP_BOOLAND", f"match {a.name} {{ true => {c.name}, false => false, }}"
    )


def choose(b, cond, yes, no):
    if yes == no:
        return yes
    if yes.width != no.width:
        raise ValueError(f"Choice between {yes.width} and {no.width}")
    return b.emit(
        "selected",
        yes.width,
        [cond, yes, no],
        "OP_ROT OP_IF OP_DROP OP_ELSE OP_NIP OP_ENDIF",
        f"match {cond.name} {{ true => {yes.name}, false => {no.name}, }}",
    )


def word_op(b, op, a, c):
    a, c = fit(b, a, 8), fit(b, c, 8)
    if a.data is not None and c.data is not None and op in ("add", "sub"):
        x, y = (int.from_bytes(v.data, "big") for v in (a, c))
        return uint((x + y if op == "add" else x - y) % (1 << 64), 8)
    x, y = a.name, c.name
    operands = "OP_BYTEREV OP_SWAP OP_BYTEREV OP_SWAP"
    if op == "lt":
        sign = "0x8000000000000000"
        return b.emit(
            "less",
            BOOL,
            [a, c],
            f"{push(bytes.fromhex(sign[2:]))} OP_XOR OP_SWAP {sign} OP_XOR OP_SWAP {operands} OP_LESSTHAN",
            f"jet::lt_64(jet::xor_64({x}, {sign}), jet::xor_64({y}, {sign}))",
        )
    if op == "le":
        return b.emit("at_most", BOOL, [a, c], operands + " OP_LESSTHANOREQUAL", f"jet::le_64({x}, {y})")
    jet = "add" if op == "add" else "subtract"
    opcode = "OP_ADD" if op == "add" else "OP_SWAP 0x000000000000000001 OP_ADD OP_SWAP OP_SUB"
    name = "word_" + op
    return raw_call(
        b,
        name,
        [a, c],
        8,
        f"{operands} {opcode} {pad_le(8)} OP_BYTEREV",
        f"fn {name}(a: u64, b: u64) -> u64 {{\n    let (_, low): (bool, u64) = jet::{jet}_64(a, b);\n    low\n}}",
    )


def sha_prefix(b, values):
    name = "prefix_" + key(v.width for v in values)
    if name not in b.library.functions:
        params = ", ".join(f"x{i}: {type_name(v.width)}" for i, v in enumerate(values))
        lines = [f"fn {name}({params}) -> Ctx8 {{", "    let ctx: Ctx8 = jet::sha_256_ctx_8_init();"]
        for i, v in enumerate(values):
            if v.width in (*WORDS, 64, 128, 256, 512):
                expr = f"jet::sha_256_ctx_8_add_{v.width}(ctx, x{i})"
            else:
                b.library.raw(
                    "add_byte",
                    "",
                    "fn add_byte(byte: u8, ctx: Ctx8) -> Ctx8 { jet::sha_256_ctx_8_add_1(ctx, byte) }",
                )
                expr = (
                    f"fold::<add_byte, 4>(x{i}, ctx)"
                    if v.width == SHORT
                    else f"array_fold::<add_byte, {v.width}>(x{i}, ctx)"
                )
            lines.append(f"    let ctx: Ctx8 = {expr};")
        lines += ["    ctx", "}"]
        b.library.raw(
            name,
            " ".join(["OP_CAT"] * (len(values) - 1)) or ("OP_0" if not values else "# identity"),
            "\n".join(lines),
        )
    return b.call(name, values, "Ctx8")


def digest(b, values, width=32):
    ctx = sha_prefix(b, [v for v in values if v.width])
    full = b.emit("digest", 32, [ctx], "OP_SHA256", f"jet::sha_256_ctx_8_finalize({ctx.name})")
    return slice_bits(b, full, 0, width * 8, width)


def digits(b, value, start, bits, count):
    name = f"digits_{value.width}_{start}_{bits}_{count}"

    def build(f, src):
        return join(f, [slice_bits(f, src, start + i * bits, bits, 1) for i in range(count)])

    b.library.define(name, [("source", value.width)], build)
    return b.call(name, [value], count)


def sum_distances(b, value, pivot, width):
    step = f"distance_from_{pivot}"
    b.library.raw(
        step,
        "",
        f"""fn {step}(digit: u8, total: u16) -> u16 {{
    let (_, diff): (bool, u8) = jet::subtract_8(jet::max_8(digit, {pivot}), jet::min_8(digit, {pivot}));
    let (_, sum): (bool, u16) = jet::add_16(total, <(u8, u8)>::into((0, diff)));
    sum
}}""",
    )
    name = f"distance_sum_{value.width}_{pivot}"
    code = (
        f"fn {name}(digits: {type_name(value.width)}) -> u16 {{\n"
        f"    array_fold::<{step}, {value.width}>({to_array('digits', value.width)}, 0)\n}}"
    )
    gsr = (
        f"OP_0 {value.width} * [ OP_OVER OP_1 OP_LEFT {number(pivot)} OP_2DUP OP_MAX "
        f"OP_TOALTSTACK OP_MIN OP_FROMALTSTACK OP_SWAP OP_SUB OP_ADD OP_SWAP "
        f"OP_DUP OP_SIZE OP_NIP OP_1SUB OP_RIGHT OP_SWAP ] OP_NIP {pad_le(2)} OP_BYTEREV"
    )
    v = raw_call(b, name, [value], 2, gsr, code)
    if width == 1:
        b.require(word_op(b, "le", v, uint(255, 1)))
    return fit(b, v, width)


def chain(b, ctx, state, start, end, counter, size):
    if start.width != 1:
        b.require(word_op(b, "le", start, uint(end, 1)))
        start = fit(b, start, 1)
    name = f"chain_{end}_{counter}_{size}"
    if name not in b.library.functions:
        ty = type_name(size)
        state_ty = f"(Ctx8, u8, {ty})"
        step = f"chain_round_{counter}_{size}"
        if step not in b.library.functions:
            f = Body(b.library, "round_hash", [("ctx", "Ctx8"), ("j", 1), ("node", size)])
            ctx0, j, node = f.params
            tag = fit(f, j, counter)
            c = f.emit(
                "address", "Ctx8", [ctx0, tag], "OP_CAT", f"jet::sha_256_ctx_8_add_{counter}(ctx, {tag.name})"
            )
            c = f.emit("state", "Ctx8", [c, node], "OP_CAT", f"jet::sha_256_ctx_8_add_{size}({c.name}, node)")
            h = f.emit("digest", 32, [c], "OP_SHA256", f"jet::sha_256_ctx_8_finalize({c.name})")
            short = slice_bits(f, h, 0, size * 8, size)
            round_name = f"round_hash_{counter}_{size}"
            f.name = round_name
            b.library.functions[round_name] = f.finish(short)
            b.library.raw(
                step,
                "",
                f"""fn {step}(j: u8, state: {state_ty}) -> {state_ty} {{
    let (ctx, start, node): {state_ty} = state;
    let next: {ty} = match jet::le_8(start, j) {{
        true => {round_name}(ctx, j, node),
        false => node,
    }};
    (ctx, start, next)
}}""",
            )
        code = f"""fn {name}(ctx: Ctx8, start: u8, node: {ty}) -> {ty} {{
    assert!(jet::le_8(start, {end}));
    let rounds: [u8; {end}] = [{", ".join(map(str, range(end)))}];
    let (_, _, last): {state_ty} = array_fold::<{step}, {end}>(rounds, (ctx, start, node));
    last
}}"""
        gsr = (
            f"OP_OVER {number(end)} OP_LESSTHANOREQUAL OP_VERIFY OP_0\n"
            f"{end} * [ OP_DUP OP_3 OP_PICK OP_GREATERTHANOREQUAL OP_IF\n"
            f"    OP_3 OP_PICK OP_OVER {pad_le(counter)} OP_BYTEREV OP_CAT OP_2 OP_PICK OP_CAT "
            f"OP_SHA256 {number(size)} OP_LEFT OP_ROT OP_DROP OP_SWAP\n"
            f"OP_ENDIF OP_1ADD ] OP_DROP OP_NIP OP_NIP"
        )
        b.library.raw(name, gsr, code)
    return b.call(name, [ctx, start, state], size)


def merkle_path(b, prefix, index, node, siblings, depth, width, size, leaf):
    name = f"path_{'leaf' if leaf else 'node'}_{depth}_{width}_{size}_{prefix.width}_{index.width}"

    def build(f, addr, idx, cur, path):
        idx = fit(f, idx, width)
        if leaf:
            cur = digest(f, [addr, uint(0, width), idx, cur], size)
        for h in range(1, depth + 1):
            sibling = slice_bits(f, path, (h - 1) * size * 8, size * 8, size)
            right = equal(f, slice_bits(f, idx, width * 8 - 1, 1, 1), uint(1, 1))
            idx = slice_bits(f, idx, 0, width * 8 - 1, width)
            cur = digest(
                f,
                [addr, uint(h, width), idx, choose(f, right, sibling, cur), choose(f, right, cur, sibling)],
                size,
            )
        return cur

    values = [prefix, index, node, siblings]
    b.library.define(
        name, list(zip(("address", "index", "node", "siblings"), (v.width for v in values))), build
    )
    return b.call(name, values, size)
