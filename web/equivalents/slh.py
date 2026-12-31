"""SLH-DSA hypertree verification shared by the FIPS and SHRINCS examples."""

from operations import digits, finish_hash, join, merkle_path, pad_le, sha_prefix, slice_bits, sum_distances
from source import number, type_name, uint
from winternitz import ChainBatch


def fors_depth(count, body, tail):
    if len(body) != 3 or len(tail) < 3 or tail[1][0] != "REPEAT" or not is_hypertree(tail[1][2], tail[2:]):
        return None
    if tail[0][:2] != ("HASH", ["r13", "16", "r2", "b0", "r9", "b4", "r10", "z8", f"pop(m0):{count}"]):
        return None
    return _opening_depth(count, body)


def _opening_depth(count, body):
    for height in (12, 13):
        if [(op, args) for op, args, _, _ in body] == [
            ("SLICE", ["r12", "bits[i]", "r8", "0", str(height), "2"]),
            ("JOIN_BITS", ["r12", "i", "r12", str(height), "4"]),
            ("PATH", ["push(m0)", "r11", "r12", f"leaf:{height}", "4:16", "witness"]),
        ] and count * height <= 192:
            return height
    return None


def fors_public_key(b, address, challenge, proof, public_key, depth):
    count = proof.width.count
    challenge = slice_bits(b, challenge, 0, 192, 24)
    recover = f"recover_fors_tree_{depth}"
    b.library.define(recover, [
        ("address", address.width), ("index", 4), ("secret", 16), ("siblings", depth * 16),
    ], lambda f, a, i, s, p: merkle_path(f, a, i, s, p, depth, 4, 16, True))
    step = f"next_fors_tree_{depth}"
    addr = type_name(address.width)
    state = b.library.alias("ForsState", f"({addr}, [u64; 3], u32, Ctx8)")
    tree_proof = b.library.alias("ForsTreeProof", proof.width.element)
    # Keep the challenge in a 192-bit window. Each tree consumes its top
    # 'depth' bits and authenticates the secret at tree * 2^depth + digit.
    advance = f"""OP_4 OP_PICK OP_4 OP_PICK {number(192 - depth)} OP_DOWNSHIFT
OP_4 OP_PICK {number(depth)} OP_UPSHIFT OP_OR {pad_le(4)} OP_BYTEREV
OP_3 OP_PICK OP_16 OP_LEFT OP_4 OP_PICK OP_16 {number(16 * depth)} OP_SUBSTR
@{recover} OP_CAT OP_TOALTSTACK
OP_DUP OP_SIZE OP_NIP {number(16 * (depth + 1))} OP_SUB OP_RIGHT OP_TOALTSTACK
OP_1ADD OP_TOALTSTACK {number(depth)} OP_UPSHIFT {pad_le(24)}
OP_FROMALTSTACK OP_FROMALTSTACK OP_FROMALTSTACK"""
    b.library.raw(step, advance, f"""fn {step}(proof: {tree_proof}, state: {state}) -> {state} {{
    let (address, bits, tree, public_key): {state} = state;
    let [a, b, c]: [u64; 3] = bits;
    let digit: u32 = jet::rightmost_64_32(jet::right_shift_64({64 - depth}, a));
    let index: u32 = jet::or_32(jet::left_shift_32({depth}, tree), digit);
    let (secret, siblings): {tree_proof} = proof;
    let root: u128 = {recover}(address, index, secret, <[u128; {depth}]>::into(siblings));
    let remaining: [u64; 3] = [
        jet::or_64(jet::left_shift_64({depth}, a), jet::right_shift_64({64 - depth}, b)),
        jet::or_64(jet::left_shift_64({depth}, b), jet::right_shift_64({64 - depth}, c)),
        jet::left_shift_64({depth}, c),
    ];
    let (_, next): (bool, u32) = jet::increment_32(tree);
    (address, remaining, next, jet::sha_256_ctx_8_add_16(public_key, root))
}}""")
    name = f"fors_roots_{count}"
    b.library.raw(name, f"""OP_TOALTSTACK OP_TOALTSTACK OP_BYTEREV OP_0 OP_FROMALTSTACK OP_FROMALTSTACK
{count} * [ @{step} ]
OP_TOALTSTACK OP_2DROP OP_2DROP OP_FROMALTSTACK""",
                  f"""fn {name}(address: {addr}, challenge: [u8; 24], proof: [{tree_proof}; {count}], public_key: Ctx8) -> Ctx8 {{
    let bits: [u64; 3] = <[u8; 24]>::into(challenge);
    let (_, _, _, result): {state} =
        array_fold::<{step}, {count}>(proof, (address, bits, 0, public_key));
    result
}}""")
    return finish_hash(b, b.call(name, [address, challenge, proof, public_key], "Ctx8"), 16)


def _lines(code):
    return [" ".join([op, *args]) for op, args, _, _ in code]


def layer_zero_fors(body):
    """Recognize the FORS opening that shares the first layer's address."""
    if len(body) != 13 or body[1][:2] != ("IF", ["i"]):
        return None
    yes, no = body[1][2:]
    if yes or len(no) != 3 or no[1][0] != "REPEAT":
        return None
    count = int(no[1][1][0]) + 1
    depth = _opening_depth(count, no[1][2])
    if depth and _lines(no) == [
        "JOIN r11 r14 b3 r10", f"REPEAT {count - 1}", f"HASH r13 16 r14 b4 r10 z8 pop(m0):{count}",
    ]:
        return count, depth
    return None


def is_hypertree(body, tail):
    if len(body) == 13:
        # At ordinal zero, the false arm supplies the initial WOTS message.
        if not layer_zero_fors(body) or _lines(body[:7]) != [
            "JOIN r14 r4 z48 i r9", "IF i", "DIGITS push(m0) r13 0 4 32",
            "REDUCE L1 r0 m0[0] 15 2", "BYTEREV r0 r0", "DIGITS push(m0) r0 4 4 3", "JOIN r12 pop(m0):2",
        ]:
            return False
    elif len(body) != 12 or _lines(body[:6]) != [
        "JOIN r14 r2 i r9", "DIGITS r12 r13 0 4 32", "REDUCE L1 r0 r12 15 2",
        "BYTEREV r0 r0", "DIGITS r0 r0 4 4 3", "JOIN r12 r12 r0",
    ]:
        return False
    if _lines(body[-6:]) != [
        "REPEAT 34", "HASH r13 16 r14 b1 r10 z8 pop(m0):35", "JOIN r11 r14 b2 z4",
        "PATH r13 r11 r10 node:9 4:16 r13", "SLICE r10 bits r9 55 9 4", "SLICE r9 bits r9 0 55 8",
    ] or _lines(body[-6][2]) not in [
        ["SLICE r0 bytes[i] r12 0 1 1", "READ r6 16", "CHAIN push(m0) r6 r0 15 4:16 r14 b0 r10 z3 i"],
        ["CHAIN push(m0) witness r12[i] 15 4:16 r14 b0 r10 z3 i"],
    ]:
        return False
    # These continuations consume just the root and, in compact SLH, the
    # next leaf index. Other programs keep the ordinary instruction path.
    if len(tail) == 3 and tail[0][:2] == ("HASH", ["r13", "32", "b0", "r10", "r13"]):
        if tail[1][:2] != ("PATH", ["r13", "b1", "r10", "node:9", "4:32", "r13"]):
            return False
        tail = tail[2:]
    return (len(tail) == 1 and tail[0][0] == "VERIFY_EQUAL" and tail[0][1][0] == "r13"
            and (tail[0][1][1] == "r5" or tail[0][1][1].startswith("0x")))


def recover_layer(b, seed, layer, tree, leaf, message, openings, siblings):
    message_digits = digits(b, message, 0, 4, 32)
    checksum = sum_distances(b, message_digits, 15, 2)
    all_digits = join(b, [message_digits, digits(b, checksum, 4, 4, 3)])
    address = [seed, layer, tree]
    chains = sha_prefix(b, [*address, uint(0, 1), leaf, uint(0, 3)])
    public_key = sha_prefix(b, [*address, uint(1, 1), leaf, uint(0, 8)])
    tips = ChainBatch(chains, all_digits, openings, 35, 15, 4, 16)
    node = finish_hash(b, tips.hash_into(b, public_key), 16)
    return merkle_path(b, join(b, [*address, uint(2, 1), uint(0, 4)]), leaf, node, siblings, 9, 4, 16, False)


def hypertree(b, seed, tree, leaf, root, proof, keep_leaf):
    lib = b.library
    lib.define("recover_slh_layer", [
        ("seed", 64), ("layer", 1), ("tree", 8), ("leaf", 4), ("message", 16),
        ("openings", 35 * 16), ("siblings", 9 * 16),
    ], recover_layer)
    layout = proof.width
    count = layout.count
    state = lib.alias("HypertreeState", "([u8; 64], u8, u64, u32, u128)")
    layer_proof = lib.alias("LayerProof", layout.element)
    # Stack between GSR iterations: seed, tree, leaf, root, proof tape, layer.
    advance = f"""OP_5 OP_PICK OP_OVER {pad_le(1)} OP_6 OP_PICK OP_6 OP_PICK OP_6 OP_PICK
OP_6 OP_PICK {number(560)} OP_LEFT OP_7 OP_PICK {number(560)} {number(144)} OP_SUBSTR
@recover_slh_layer OP_TOALTSTACK OP_1ADD OP_TOALTSTACK
OP_DUP OP_SIZE OP_NIP {number(704)} OP_SUB OP_RIGHT OP_TOALTSTACK OP_2DROP
OP_BYTEREV OP_DUP OP_9 OP_DOWNSHIFT {pad_le(8)} OP_BYTEREV
OP_SWAP 0xff01 OP_AND {pad_le(4)} OP_BYTEREV
OP_FROMALTSTACK OP_FROMALTSTACK OP_FROMALTSTACK OP_ROT OP_ROT"""
    lib.raw("next_slh_layer", advance, f"""fn next_slh_layer(proof: {layer_proof}, state: {state}) -> {state} {{
    let (seed, layer, tree, leaf, message): {state} = state;
    let (openings, siblings): {layer_proof} = proof;
    let root: u128 = recover_slh_layer(seed, layer, tree, leaf, message,
        <[u128; 35]>::into(openings), <[u128; 9]>::into(siblings));
    let (_, next): (bool, u8) = jet::increment_8(layer);
    let next_leaf: u32 = jet::and_32(jet::rightmost_64_32(tree), 511);
    (seed, next, jet::right_shift_64(9, tree), next_leaf, root)
}}""")
    name = f"verify_hypertree_{count}"
    output = "(u128, u32)" if keep_leaf else 16
    last = "OP_SWAP OP_CAT" if keep_leaf else "OP_NIP"
    result = "(root, next_leaf)" if keep_leaf else "root"
    lib.raw(name, f"OP_0\n{count} * [ @next_slh_layer ]\nOP_2DROP {last} OP_NIP OP_NIP",
            f"""fn {name}(seed: [u8; 64], tree: u64, leaf: u32, message: u128, proof: [{layer_proof}; {count}]) -> {type_name(output)} {{
    let (_, _, _, {'next_leaf' if keep_leaf else '_'}, root): {state} =
        array_fold::<next_slh_layer, {count}>(proof, (seed, 0, tree, leaf, message));
    {result}
}}""")
    verified = b.call(name, [seed, tree, leaf, root, proof], output)
    if not keep_leaf:
        return verified, None
    root = b.emit("root", 16, [verified], "OP_16 OP_LEFT",
                  f"{{ let (root, _): {output} = {verified.name}; root }}")
    leaf = b.emit("leaf", 4, [verified], "OP_4 OP_RIGHT",
                  f"{{ let (_, leaf): {output} = {verified.name}; leaf }}")
    return root, leaf
