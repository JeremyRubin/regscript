"""The five covenant policies expressed against the host transaction."""

from hashlib import sha256

from source import number, type_name


def tag(name):
    return sha256(name.encode()).digest() * 2


def hash_fn(name, params, pieces, *, double=False):
    args = ", ".join(f"{key}: {type_name(width)}" for key, width in params)
    lines = [f"fn {name}({args}) -> u256 {{", "    let ctx: Ctx8 = jet::sha_256_ctx_8_init();"]
    for piece in pieces:
        if isinstance(piece, bytes):
            while piece:
                n = next(n for n in (64, 32, 16, 8, 4, 2, 1) if n <= len(piece))
                lines.append(f"    let ctx: Ctx8 = jet::sha_256_ctx_8_add_{n}(ctx, 0x{piece[:n].hex()});")
                piece = piece[n:]
        else:
            expr, n = piece
            update = (f"jet::sha_256_ctx_8_add_{n}(ctx, {expr})" if n in (1, 2, 4, 8, 16, 32, 64)
                      else f"array_fold::<hash_byte, {n}>({expr}, ctx)")
            lines.append(f"    let ctx: Ctx8 = {update};")
    if double:
        lines.append("    let ctx: Ctx8 = jet::sha_256_ctx_8_add_32(jet::sha_256_ctx_8_init(), jet::sha_256_ctx_8_finalize(ctx));")
    return "\n".join([*lines, "    jet::sha_256_ctx_8_finalize(ctx)", "}"])


def covenant(entry, policy):
    kind = entry["id"].removeprefix("introspection-")
    fee, sequence = policy["fee"], policy["sequence"]
    outputs = 2 if kind == "caboose-counter" else 1
    gsr_defs, functions = [], []
    gsr = [f"""# One version-2 input, zero locktime, fixed sequence, no annex.
0x001000000000 OP_TX OP_1 OP_NUMEQUALVERIFY
0x004000000000 OP_TX {number(outputs)} OP_NUMEQUALVERIFY
0x000700000000 OP_TX 0x0200000000000000 OP_EQUALVERIFY
0x000000102000 OP_TX {number(sequence)} OP_NUMEQUALVERIFY
0x000002000000 OP_TX OP_0 OP_EQUALVERIFY
# Output zero keeps the spent value less the {fee:,}-sat fee.
0x000000100400 OP_TX OP_DUP {number(fee)} OP_GREATERTHAN OP_VERIFY
{number(fee)} OP_SUB OP_0 0x000000030001 OP_TX OP_NUMEQUALVERIFY"""]
    sim = [f"""    assert!(jet::eq_32(jet::num_inputs(), 1));
    assert!(jet::eq_32(jet::num_outputs(), {outputs}));
    assert!(jet::eq_32(jet::version(), 2));
    assert!(jet::eq_32(jet::lock_time(), 0));
    assert!(jet::eq_32(jet::current_sequence(), 0x{sequence:08x}));
    assert!(is_none::<u256>(jet::current_annex_hash()));
    let spent: u64 = jet::current_value();
    assert!(jet::lt_64({fee}, spent));
    let (_, payout): (bool, u64) = jet::subtract_64(spent, {fee});
    assert!(jet::eq_64(unwrap(jet::output_value(0)), payout));"""]
    script = ("script", 34)
    if kind != "matt-counter":
        # READ_INPUT bound the length of the spent script to 34 bytes. GSR
        # exposes the bytes directly; Bitcoin Simplicity exposes their hash.
        gsr.append("0x000000100800 OP_TX OP_SIZE 0x22 OP_NUMEQUALVERIFY OP_DROP")
        functions.extend([
            "fn hash_byte(byte: u8, ctx: Ctx8) -> Ctx8 { jet::sha_256_ctx_8_add_1(ctx, byte) }",
            hash_fn("hash_script", [script], [script]),
        ])
        sim.append("    let script: [u8; 34] = witness::SPENT_SCRIPT;\n"
                   "    assert!(jet::eq_256(hash_script(script), jet::current_script_hash()));")
    if kind != "caboose-counter":
        head, root = ("prefix", 2), ("root", 32)
        functions.append(hash_fn("witness_program_hash", [head, root], [head, root]))
    if kind in ("vault-trigger", "matt-counter"):
        gsr_defs.append(f"""OP_MACRO tap_branch {{
    OP_2DUP OP_BYTEREV OP_SWAP OP_BYTEREV OP_LESSTHAN OP_IF OP_SWAP OP_ENDIF
    OP_CAT 0x{tag("TapBranch").hex()} OP_SWAP OP_CAT OP_SHA256
}}""")

    if kind in ("vault-withdraw", "vault-recover"):
        key = policy["payoutKey"]
        gsr.append(f"# Pay the committed key.\nOP_0 0x000000030002 OP_TX 0x5120{key} OP_EQUAL")
        sim.append(f"    let destination: u256 = witness_program_hash(0x5120, 0x{key});\n"
                   "    assert!(jet::eq_256(unwrap(jet::output_script_hash(0)), destination));")
    elif kind == "vault-trigger":
        prefix = tag("TapLeaf") + bytes.fromhex(policy["leafPrefix"])
        suffix = bytes.fromhex(policy["leafSuffix"])
        recovery, hot = policy["recoveryLeaf"], policy["hotKey"]
        gsr.append(f"""# Witness from the top: chosen payout key, then hot-key signature.
OP_SIZE 0x20 OP_NUMEQUALVERIFY 0x{prefix.hex()} OP_SWAP OP_CAT
0x{suffix.hex()} OP_CAT OP_SHA256
0x{recovery} OP_CALLMACRO tap_branch 0x5220 OP_SWAP OP_CAT
OP_0 0x000000030002 OP_TX OP_EQUALVERIFY
OP_SIZE 0x40 OP_NUMEQUALVERIFY 0x{hot} OP_CHECKSIG""")
        key = ("payout_key", 32)
        functions.append(hash_fn("delayed_leaf", [key], [prefix, key, suffix]))
        sim.append(f"""    let leaf: u256 = delayed_leaf(witness::PAYOUT_KEY);
    let root: u256 = jet::build_tapbranch(leaf, 0x{recovery});
    assert!(jet::eq_256(unwrap(jet::output_script_hash(0)), witness_program_hash(0x5220, root)));
    jet::bip_0340_verify((0x{hot}, jet::sig_all_hash()), witness::HOT_SIGNATURE);""")
    elif kind == "matt-counter":
        prefix = tag("TapLeaf") + bytes.fromhex(policy["stateLeaf"])
        gsr_defs.append(f"""OP_MACRO counter_script {{
    0x{prefix.hex()} OP_SWAP OP_CAT OP_SHA256
    0x000008000000 OP_TX OP_CALLMACRO tap_branch 0x5220 OP_SWAP OP_CAT
}}""")
        gsr.append("""# Open the spent state and commit the same contract to its successor.
OP_SIZE OP_1 OP_NUMEQUALVERIFY OP_DUP OP_CALLMACRO counter_script
0x000000100800 OP_TX OP_EQUALVERIFY
OP_DUP 0xff OP_LESSTHAN OP_VERIFY OP_1ADD OP_CALLMACRO counter_script
OP_0 0x000000030002 OP_TX OP_EQUAL""")
        state = ("counter", 1)
        functions.append(hash_fn("state_leaf", [state], [prefix, state]))
        functions.append("""fn counter_script_hash(counter: u8) -> u256 {
    let root: u256 = jet::build_tapbranch(jet::tapleaf_hash(), state_leaf(counter));
    witness_program_hash(0x5220, root)
}""")
        sim.append("""    let counter: u8 = witness::COUNTER;
    assert!(jet::eq_256(jet::current_script_hash(), counter_script_hash(counter)));
    let (overflow, next): (bool, u8) = jet::increment_8(counter);
    assert!(jet::eq_1(<bool>::into(overflow), 0));
    assert!(jet::eq_256(unwrap(jet::output_script_hash(0)), counter_script_hash(next)));""")
    elif kind == "caboose-counter":
        gsr.append("""# Witness from the top: parent's input outpoint, then its one-byte counter.
OP_SIZE 0x24 OP_NUMEQUALVERIFY 0x0200000001 OP_SWAP OP_CAT 0x00fdffffff02 OP_CAT
0x000100100400 OP_TX OP_CAT 0x000100100800 OP_TX OP_CAT
0x0000000000000000036a01 OP_CAT OP_OVER OP_SIZE OP_1 OP_NUMEQUALVERIFY OP_CAT
0x00000000 OP_CAT OP_HASH256 0x000000100100 OP_TX OP_EQUALVERIFY
0x000000100200 OP_TX OP_0 OP_NUMEQUALVERIFY
# Output zero repeats the contract. Output one publishes its next state.
0x000000100800 OP_TX OP_0 0x000000030002 OP_TX OP_EQUALVERIFY
OP_1 0x000000030001 OP_TX OP_0 OP_NUMEQUALVERIFY
OP_DUP 0xff OP_LESSTHAN OP_VERIFY OP_1ADD 0x6a01 OP_SWAP OP_CAT
OP_1 0x000000030002 OP_TX OP_EQUAL""")
        functions.append("""fn little_endian_value(value: u64) -> u64 {
    let [a,b,c,d,e,f,g,h]: [u8; 8] = <u64>::into(value);
    <[u8; 8]>::into([h,g,f,e,d,c,b,a])
}""")
        prev, amount, state = ("funding_outpoint", 36), ("amount", 8), ("counter", 1)
        functions.append(hash_fn("parent_txid", [prev, amount, script, state], [
            bytes.fromhex("0200000001"), prev, bytes.fromhex("00fdffffff02"), ("little_endian_value(amount)", 8),
            b"\x22", script, bytes.fromhex("0000000000000000036a01"), state, bytes(4),
        ], double=True))
        functions.append(hash_fn("caboose_hash", [state], [b"\x6a\x01", state]))
        sim.append("""    let counter: u8 = witness::COUNTER;
    let (txid, vout): (u256, u32) = jet::current_prev_outpoint();
    assert!(jet::eq_32(vout, 0));
    assert!(jet::eq_256(txid, parent_txid(witness::PARENT_FUNDING_OUTPOINT, spent, script, counter)));
    assert!(jet::eq_256(unwrap(jet::output_script_hash(0)), jet::current_script_hash()));
    assert!(jet::eq_64(unwrap(jet::output_value(1)), 0));
    let (overflow, next): (bool, u8) = jet::increment_8(counter);
    assert!(jet::eq_1(<bool>::into(overflow), 0));
    assert!(jet::eq_256(unwrap(jet::output_script_hash(1)), caboose_hash(next)));""")
    else:
        raise ValueError(f"Unknown covenant {kind}")
    if gsr_defs:
        gsr[0] = "# Spending condition\n" + gsr[0]
    return dict(
        gsr="\n\n".join([f"# {entry['label']}", *gsr_defs, *gsr]) + "\n",
        simplicity="\n\n".join([f'simc "0.10.0";\n// {entry["label"]}', *functions,
                                 "fn main() {\n" + "\n\n".join(sim) + "\n}"]) + "\n",
    )
