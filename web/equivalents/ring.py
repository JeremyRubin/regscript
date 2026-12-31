"""Native operations for the base-five challenge in the layered RING policy."""

from operations import BOOL, SHORT, array_shift, chain, choose, digest, fit, pad_le, raw_call, sha_prefix, slice_bits
from source import number, to_array, type_name, uint


def complementary_pairs(b, digits, count):
    step = "complementary_base_five_pair"
    # A field of 25 or more would read past the original 5-by-5 table.
    script = (f"OP_DUP 0x19 OP_LESSTHAN OP_VERIFY 0x18 OP_SWAP OP_SUB OP_5 OP_2DUP "
              f"OP_DIV {pad_le(1)} OP_TOALTSTACK OP_MOD {pad_le(1)} OP_FROMALTSTACK OP_SWAP OP_CAT")
    b.library.raw(step, script, f"""fn {step}(digit: u8) -> u16 {{
    assert!(jet::lt_8(digit, 25));
    let (_, complement): (bool, u8) = jet::subtract_8(24, digit);
    let (high, low): (u8, u8) = jet::div_mod_8(complement, 5);
    <(u8, u8)>::into((high, low))
}}""")
    pair_array = f"[u16; {count}]"
    shift = array_shift(b.library, count, "u16")
    collect = f"collect_pair_{count}"
    b.library.raw(collect, "", f"""fn {collect}(digit: u8, pairs: {pair_array}) -> {pair_array} {{
    let (_, result): (u16, {pair_array}) = {shift}(pairs, {step}(digit));
    result
}}""")
    name = f"decode_pairs_{count}"
    ty = type_name(count)
    code = f"""fn {name}(digits: {ty}) -> {type_name(2 * count)} {{
    let pairs: {pair_array} = array_fold::<{collect}, {count}>({to_array('digits', count)}, [{", ".join(["0"] * count)}]);
    <{pair_array}>::into(pairs)
}}"""
    script = (f"OP_0\n{count} * [ OP_OVER OP_1 OP_LEFT @{step} OP_CAT "
              "OP_SWAP OP_DUP OP_SIZE OP_NIP OP_1SUB OP_RIGHT OP_SWAP ] OP_NIP")
    return raw_call(b, name, [digits], 2 * count, script, code)


def ring_address(b, v):
    # Ring indices lie in [0, 16381); the minimal positive ScriptNum
    # requires a second byte already at 128 (including a zero sign byte).
    name = "ring_address"
    script = (
        "OP_BYTEREV OP_0 OP_ADD OP_DUP OP_0NOTEQUAL OP_IF OP_DUP OP_SIZE OP_NIP OP_1 "
        "OP_EQUAL OP_IF OP_DUP 0x80 OP_GREATERTHANOREQUAL OP_IF 0x00 OP_CAT OP_ENDIF OP_ENDIF OP_ENDIF"
    )
    sim = """fn ring_address(index: u64) -> List<u8, 4> {
    let [_, _, _, _, _, _, hi, lo]: [u8; 8] = <u64>::into(index);
    match jet::eq_64(index, 0) {
        true => list![],
        false => match jet::lt_64(index, 128) {
            true => list![lo],
            false => list![lo, hi],
        },
    }
}"""
    return raw_call(b, name, [v], SHORT, script, sim)


def is_ring_walk(body, tail):
    # The inputs to the two branches are bytes from three parallel streams.
    # The sign of the edge selects the sibling index and child hash order.
    def lines(code):
        return [" ".join([op, *args]) for op, args, _, _ in code]

    if lines(body) != [
        "SLICE r7 bits[i] r3 0 1 8", "CHAIN r11 r11 b0 4 1:16 b3 r0 i r8",
        "READ r12 16", "SLICE r14 bytes[i] r13 1 1 1", "SLICE r6 bytes[i] r2 0 2 8",
        "BYTEREV r6 r6", "IF r7",
    ]:
        return False
    right, left = body[-1][2:]
    return (lines(right) == ["LT r7 r5 r6", "SUB r5 r5 r6", "IF r7", "PACK r8 r5 scriptnum",
                             "CHAIN r12 r12 r14 4 1:16 b3 r0 i r8", "HASH r11 16 b4 r0 i r8 r12 r11"]
            and lines(right[2][2]) == ["ADD r5 r5 r1"] and not right[2][3]
            and lines(left) == ["ADD r9 r5 r6", "LT r7 r9 r1", "IF r7", "PACK r9 r9 scriptnum",
                                "CHAIN r12 r12 r14 4 1:16 b3 r0 i r9", "HASH r11 16 b4 r0 i r8 r11 r12"]
            and not left[2][2] and lines(left[2][3]) == ["SUB r9 r9 r1"]
            and lines(tail[:5]) == ["BYTEREV r5 r5", "VERIFY_EQUAL r5 r4", "JOIN r0 b5 r0",
                                    "PATH r11 r0 r4 node:14 2:16 r11", "POP r1 m1"])


def ring_edge(b, base, layer, index, right, start, offset, node, opening):
    modulus = 16381
    script = (f"OP_TOALTSTACK OP_BYTEREV OP_SWAP OP_BYTEREV OP_SWAP OP_FROMALTSTACK "
              f"OP_IF OP_SWAP {number(modulus)} OP_ADD OP_SWAP OP_SUB OP_ELSE OP_ADD OP_ENDIF "
              f"{number(modulus)} OP_MOD {pad_le(8)} OP_BYTEREV")
    code = """fn ring_sibling(index: u64, offset: u16, right: bool) -> u64 {
    let i: u16 = jet::rightmost_64_16(index);
    let (_, sum): (bool, u16) = match right {
        true => {
            let (_, extended): (bool, u16) = jet::add_16(i, 16381);
            jet::subtract_16(extended, offset)
        }
        false => jet::add_16(i, offset),
    };
    let (_, sibling): (u16, u16) = jet::div_mod_16(sum, 16381);
    <(u32, u32)>::into((0, <(u16, u16)>::into((0, sibling))))
}"""
    sibling = raw_call(b, "ring_sibling", [index, offset, right], 8, script, code)
    parent = choose(b, right, sibling, index)
    current_address, sibling_address = ring_address(b, index), ring_address(b, sibling)
    parent_address = choose(b, right, sibling_address, current_address)
    prefix = [uint(3, 1), base, layer]
    current = chain(b, sha_prefix(b, [*prefix, current_address]), node, uint(0, 1), 4, 1, 16)
    other = chain(b, sha_prefix(b, [*prefix, sibling_address]), opening, start, 4, 1, 16)
    left = choose(b, right, other, current)
    right_node = choose(b, right, current, other)
    root = digest(b, [uint(4, 1), base, layer, parent_address, left, right_node], 16)
    return b.emit("parent", "(u64, u128)", [parent, root], "OP_CAT", f"({parent.name}, {root.name})")


def ring_walk(b, base, flags, starts, offsets, index, node, proof):
    count = proof.width // 16
    table = offsets.data
    first_offset = int.from_bytes(table[:2], "big")
    assert table == b"".join(((first_offset << i) % 16381).to_bytes(2, "big") for i in range(count))
    flags = fit(b, flags, 8)
    starts = slice_bits(b, starts, 8, 8 * count, count)
    lib = b.library
    lib.define("ring_edge", [("base", base.width), ("layer", 1), ("index", 8), ("right", BOOL),
                             ("start", 1), ("offset", 2), ("node", 16), ("opening", 16)], ring_edge)
    shift = array_shift(lib, count, "u8")
    base_ty = type_name(base.width)
    state = lib.alias("RingState", f"({base_ty}, u64, [u8; {count}], u8, u16, u64, u128)")
    # GSR carries base, direction bits, starts, openings, layer, offset
    # and a pair containing the current index and root.
    advance = f"""OP_6 OP_PICK OP_3 OP_PICK {pad_le(1)} OP_2 OP_PICK OP_8 OP_LEFT
OP_8 OP_PICK {number(1 << 47)} OP_AND OP_0NOTEQUAL OP_8 OP_PICK OP_1 OP_LEFT
OP_6 OP_PICK {pad_le(2)} OP_BYTEREV OP_6 OP_PICK OP_16 OP_RIGHT OP_10 OP_PICK OP_16 OP_LEFT
@ring_edge OP_NIP OP_TOALTSTACK OP_2MUL {number(16381)} OP_MOD OP_TOALTSTACK
OP_1ADD OP_TOALTSTACK OP_DUP OP_SIZE OP_NIP OP_16 OP_SUB OP_RIGHT OP_TOALTSTACK
OP_DUP OP_SIZE OP_NIP OP_1SUB OP_RIGHT OP_TOALTSTACK OP_2MUL
OP_FROMALTSTACK OP_FROMALTSTACK OP_FROMALTSTACK OP_FROMALTSTACK OP_FROMALTSTACK"""
    lib.raw("next_ring_edge", advance, f"""fn next_ring_edge(opening: u128, state: {state}) -> {state} {{
    let (base, flags, starts, layer, offset, index, node): {state} = state;
    let right: bool = jet::some_64(jet::and_64(flags, 0x0000800000000000));
    let (start, rest): (u8, [u8; {count}]) = {shift}(starts, 0);
    let (index, node): (u64, u128) = ring_edge(base, layer, index, right, start, offset, node, opening);
    let (_, double): (bool, u16) = jet::add_16(offset, offset);
    let (_, offset): (u16, u16) = jet::div_mod_16(double, 16381);
    let (_, next): (bool, u8) = jet::increment_8(layer);
    (base, jet::left_shift_64(1, flags), rest, next, offset, index, node)
}}""")
    script = f"""OP_CAT OP_TOALTSTACK OP_BYTEREV OP_TOALTSTACK
OP_ROT OP_BYTEREV OP_ROT OP_ROT OP_0 OP_FROMALTSTACK OP_FROMALTSTACK
{count} * [ @next_ring_edge ]
OP_TOALTSTACK OP_2DROP OP_2DROP OP_2DROP OP_FROMALTSTACK"""
    lib.raw("walk_ring", script, f"""fn walk_ring(base: {base_ty}, flags: u64, starts: [u8; {count}],
             proof: {type_name(proof.width)}, offset: u16, index: u64, node: u128) -> (u64, u128) {{
    let openings: [u128; {count}] = <{type_name(proof.width)}>::into(proof);
    let (_, _, _, _, _, index, root): {state} =
        array_fold::<next_ring_edge, {count}>(openings, (base, flags, starts, 0, offset, index, node));
    (index, root)
}}""")
    result = b.call("walk_ring", [base, flags, starts, proof, uint(first_offset, 2), index, node], "(u64, u128)")
    return (b.emit("ring_index", 8, [result], "OP_8 OP_LEFT", f"{{ let (i, _): (u64, u128) = {result.name}; i }}"),
            b.emit("ring_root", 16, [result], "OP_16 OP_RIGHT", f"{{ let (_, h): (u64, u128) = {result.name}; h }}"))
