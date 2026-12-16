"""Native operations for the base-five challenge in the layered RING policy."""

from operations import SHORT, array_shift, pad_le, raw_call
from source import to_array, type_name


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
