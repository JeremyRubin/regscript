"""Byte, word and hash operations used by the published verifier programs."""

from itertools import groupby
from textwrap import fill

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
    if n >= 16:
        # Set a bit beyond the last requested byte before taking the low n.
        return f"OP_1 {number(8 * n)} OP_UPSHIFT OP_OR {number(n)} OP_LEFT"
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
    def append(ctx, name, width):
        if width in (*WORDS, 64, 128, 256, 512):
            return f"jet::sha_256_ctx_8_add_{width}({ctx}, {name})"
        b.library.raw("add_byte", "", "fn add_byte(byte: u8, ctx: Ctx8) -> Ctx8 { jet::sha_256_ctx_8_add_1(ctx, byte) }")
        fold = "fold::<add_byte, 4>" if width == SHORT else f"array_fold::<add_byte, {width}>"
        return f"{fold}({name}, {ctx})"

    if len(values) == 1:
        value = values[0]
        expr = append("jet::sha_256_ctx_8_init()", value.name, value.width)
        return b.emit("hash_input", "Ctx8", [value], "", expr)
    name = "prefix_" + key(v.width for v in values)
    if name not in b.library.functions:
        params = ", ".join(f"x{i}: {type_name(v.width)}" for i, v in enumerate(values))
        lines = [f"fn {name}({params}) -> Ctx8 {{", "    let ctx: Ctx8 = jet::sha_256_ctx_8_init();"]
        for i, v in enumerate(values):
            lines.append(f"    let ctx: Ctx8 = {append('ctx', f'x{i}', v.width)};")
        lines += ["    ctx", "}"]
        b.library.raw(
            name,
            " ".join(["OP_CAT"] * (len(values) - 1)) or ("OP_0" if not values else ""),
            "\n".join(lines),
        )
    return b.call(name, values, "Ctx8")


def digest(b, values, width=32):
    ctx = sha_prefix(b, [v for v in values if v.width])
    return finish_hash(b, ctx, width)


def finish_hash(b, ctx, width):
    full = b.emit("digest", 32, [ctx], "OP_SHA256", f"jet::sha_256_ctx_8_finalize({ctx.name})")
    return slice_bits(b, full, 0, width * 8, width)


def array_shift(lib, count, ty):
    """Move one element in and return the previous head of a fixed array."""
    name = f"shift_{ty}_{count}"
    rest = [f"x{i}" for i in range(1, count)]

    def row(items):
        return fill(", ".join(items), width=82, subsequent_indent="        ")

    arr = f"[{ty}; {count}]"
    lib.raw(name, "", f"""fn {name}(items: {arr}, next: {ty}) -> ({ty}, {arr}) {{
    let [{row(["first", *rest])}]: {arr} = items;
    (first, [{row([*rest, "next"])}])
}}""")
    return name


def digits(b, value, start, bits, count):
    skip = 8 * value.width - start - bits * count
    if skip < 0 or not 1 <= bits <= 8:
        raise ValueError("Digit field outside its message")
    # GSR can split the complete message as one unsigned integer. Read the
    # low digit each time and prepend it to keep the wire order.
    script = (f"OP_BYTEREV {number(skip)} OP_DOWNSHIFT OP_0\n"
              f"{count} * [ OP_OVER {number((1 << bits) - 1)} OP_AND {pad_le(1)} "
              f"OP_SWAP OP_CAT OP_SWAP {number(bits)} OP_DOWNSHIFT OP_SWAP ] OP_NIP")
    if bits == 8:
        return slice_bits(b, value, start, bits * count, count)
    name = f"digits_{value.width}_{start}_{bits}_{count}"
    # Aligned power-of-two digits are already a typed Simplicity array.
    # Read packed 5-, 6- and 7-bit digits MSB first with one shared step.
    aligned = bits in (1, 2, 4) and start % bits == 0
    unit = bits if aligned else 1
    size = 8 * value.width // unit
    first, end = start // unit, (start + count * bits) // unit
    shift = array_shift(b.library, count, "u8")
    result = f"[u8; {count}]"
    tag = f"(u16, {result})" if aligned else f"(u16, u8, u8, {result})"
    fields = "digits" if aligned else "used, partial, digits"
    step = name + "_step"
    zeroes = to_array(uint(0, count).name, count)
    initial = f"0, {zeroes}" if aligned else f"0, 0, 0, {zeroes}"
    result_pattern = "_, digits" if aligned else "_, _, _, digits"
    if aligned:
        digit = "part"
        for k in (1, 2, 4):
            if unit <= k:
                digit = f"<(u{k}, u{k})>::into((0, {digit}))"
        accept = f"let (_, digits): (u8, {result}) = {shift}(digits, {digit});\n    (next, digits)"
    else:
        accept = f"""let (_, digit): (u1, u8) = jet::full_left_shift_8_1(partial, part);
    match jet::eq_8(used, {bits - 1}) {{
        true => {{ let (_, digits): (u8, {result}) = {shift}(digits, digit); (next, 0, 0, digits) }}
        false => {{ let (_, used): (bool, u8) = jet::increment_8(used); (next, used, digit, digits) }}
    }}"""
    if first or end != size:
        inside = f"jet::lt_16(pos, {end})"
        if first:
            inside = f"match jet::lt_16(pos, {first}) {{ true => false, false => {inside}, }}"
        accept = (f"match {inside} {{\n        false => (next, {fields}),\n"
                  + "        true => {\n            " + accept.replace("\n", "\n        ") + "\n        }\n    }")
    code = f"""fn {step}(part: u{unit}, state: {tag}) -> {tag} {{
    let (pos, {fields}): {tag} = state;
    let (_, next): (bool, u16) = jet::increment_16(pos);
    {accept}
}}

fn {name}(message: {type_name(value.width)}) -> {type_name(count)} {{
    let parts: [u{unit}; {size}] = <{type_name(value.width)}>::into(message);
    let ({result_pattern}): {tag} =
        array_fold::<{step}, {size}>(parts, ({initial}));
    {from_array('digits', count)}
}}"""
    return raw_call(b, name, [value], count, script, code)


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
    return b.call(chain_function(b.library, end, counter, size), [ctx, start, state], size)


def chain_function(library, end, counter, size):
    name = f"chain_{end}_{counter}_{size}"
    if name not in library.functions:
        ty = type_name(size)
        round_name = f"round_hash_{counter}_{size}"
        if round_name not in library.functions:
            f = Body(library, "round_hash", [("ctx", "Ctx8"), ("j", 1), ("node", size)])
            ctx0, j, node = f.params
            tag = fit(f, j, counter)
            c = f.emit(
                "address", "Ctx8", [ctx0, tag], "OP_CAT", f"jet::sha_256_ctx_8_add_{counter}(ctx, {tag.name})"
            )
            c = f.emit("state", "Ctx8", [c, node], "OP_CAT", f"jet::sha_256_ctx_8_add_{size}({c.name}, node)")
            h = f.emit("digest", 32, [c], "OP_SHA256", f"jet::sha_256_ctx_8_finalize({c.name})")
            short = slice_bits(f, h, 0, size * 8, size)
            f.name = round_name
            library.functions[round_name] = f.finish(short)
        # Count from the supplied digit to the end. The narrow counter still
        # has room to visit the terminal round and return its node.
        bits = next(k for k in (1, 2, 4, 8) if end < (1 << k))
        step = f"chain_step_{bits}_{counter}_{size}"
        if step not in library.functions:
            elapsed = "elapsed"
            for k in (1, 2, 4):
                if bits <= k:
                    elapsed = f"<(u{k}, u{k})>::into((0, {elapsed}))"
            library.raw(
                step,
                "",
                f"""fn {step}(node: {ty}, bounds: (Ctx8, u8, u8), elapsed: u{bits}) -> Either<{ty}, {ty}> {{
    let (ctx, start, end): (Ctx8, u8, u8) = bounds;
    let (_, round): (bool, u8) = jet::add_8(start, {elapsed});
    match jet::eq_8(round, end) {{
        true => Left(node),
        false => Right({round_name}(ctx, round, node)),
    }}
}}""",
            )
        code = f"""fn {name}(ctx: Ctx8, start: u8, node: {ty}) -> {ty} {{
    assert!(jet::le_8(start, {end}));
    unwrap_left::<{ty}>(for_while::<{step}>(node, (ctx, start, {end})))
}}"""
        gsr = (
            f"OP_OVER {number(end)} OP_LESSTHANOREQUAL OP_VERIFY OP_0\n"
            f"{end} * [ OP_DUP OP_3 OP_PICK OP_GREATERTHANOREQUAL OP_IF\n"
            f"    OP_3 OP_PICK OP_OVER {pad_le(counter)} OP_BYTEREV OP_CAT OP_2 OP_PICK OP_CAT "
            f"OP_SHA256 {number(size)} OP_LEFT OP_ROT OP_DROP OP_SWAP\n"
            f"OP_ENDIF OP_1ADD ] OP_DROP OP_NIP OP_NIP"
        )
        library.raw(name, gsr, code)
    return name


def merkle_path(b, prefix, index, node, siblings, depth, width, size, leaf):
    index = fit(b, index, width)
    if leaf:
        node = digest(b, [prefix, uint(0, width), index, node], size)
    index = fit(b, index, 4)
    ctx = sha_prefix(b, [prefix])
    word = f"hash_be{width * 8}"
    # Addresses serialize the height and parent index in exactly 'width' bytes.
    if width == 3:
        add = """let [_, hi, mid, lo]: [u8; 4] = <u32>::into(n);
    let ctx: Ctx8 = jet::sha_256_ctx_8_add_1(ctx, hi);
    jet::sha_256_ctx_8_add_2(ctx, <(u8, u8)>::into((mid, lo)))"""
    else:
        n = "n" if width == 4 else f"jet::rightmost_32_{width * 8}(n)"
        add = f"jet::sha_256_ctx_8_add_{width}(ctx, {n})"
    b.library.raw(word, "", f"fn {word}(ctx: Ctx8, n: u32) -> Ctx8 {{\n    {add}\n}}")
    ty = type_name(size)
    state = b.library.alias(f"MerkleState{size * 8}", f"(Ctx8, u32, {ty}, u32)")
    step = f"merkle_parent_{width}_{size}"
    node_hash = "jet::sha_256_ctx_8_finalize(ctx)"
    if size == 16:
        node_hash = f"{{ let (high, _): (u128, u128) = <u256>::into({node_hash}); high }}"
    assert size in (16, 32)
    # The GSR stack holds address, index (LE), node, remaining tape, height.
    step_script = f"""OP_1ADD OP_OVER {number(size)} OP_LEFT OP_3 OP_PICK
OP_5 OP_PICK OP_1 OP_AND OP_0NOTEQUAL OP_NOTIF OP_SWAP OP_ENDIF OP_CAT OP_TOALTSTACK
OP_ROT OP_DROP OP_SWAP OP_DUP OP_SIZE OP_NIP {number(size)} OP_SUB OP_RIGHT
OP_ROT OP_2DIV OP_3 OP_PICK OP_3 OP_PICK {pad_le(width)} OP_BYTEREV OP_CAT
OP_OVER {pad_le(width)} OP_BYTEREV OP_CAT OP_FROMALTSTACK OP_CAT OP_SHA256 {number(size)} OP_LEFT
OP_2SWAP OP_SWAP"""
    b.library.raw(step, step_script, f"""fn {step}(sibling: {ty}, state: {state}) -> {state} {{
    let (address, index, node, height): {state} = state;
    let (parent, side): (u32, u1) = jet::full_right_shift_32_1(0, index);
    let (_, level): (bool, u32) = jet::increment_32(height);
    let (left, right): ({ty}, {ty}) = match <u1>::into(side) {{
        true => (sibling, node), false => (node, sibling),
    }};
    let ctx: Ctx8 = {word}({word}(address, level), parent);
    let ctx: Ctx8 = jet::sha_256_ctx_8_add_{size}(ctx, left);
    let ctx: Ctx8 = jet::sha_256_ctx_8_add_{size}(ctx, right);
    (address, parent, {node_hash}, level)
}}""")
    name = f"merkle_root_{depth}_{width}_{size}"
    script = f"OP_ROT OP_BYTEREV OP_ROT OP_ROT OP_0\n{depth} * [ @{step} ]\nOP_2DROP OP_NIP OP_NIP"
    tape = type_name(siblings.width)
    code = f"""fn {name}(address: Ctx8, index: u32, leaf: {ty}, siblings: {tape}) -> {ty} {{
    let path: [{ty}; {depth}] = <{tape}>::into(siblings);
    let (_, _, root, _): {state} = array_fold::<{step}, {depth}>(path, (address, index, leaf, 0));
    root
}}"""
    return raw_call(b, name, [ctx, index, node, siblings], size, script, code)
