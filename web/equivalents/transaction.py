"""Bind the comparison to the current transaction in each target language."""

from hashlib import sha256

from operations import digest, equal, reverse
from source import Body, literal, number, uint


def script_lengths(context):
    data = bytes.fromhex(context["outputHex"])
    lengths = []
    while data:
        length = data[8]
        if length >= 253 or len(data) < 9 + length:
            raise ValueError("Expected short, serialized playground outputs")
        lengths.append(length)
        data = data[9 + length :]
    return lengths


def sighash(b, site, fixture, bitcoin_preimage):
    if not bitcoin_preimage:
        # Both policies sign the host's transaction commitment. A change of
        # leaf or language changes the signed message.
        if site == 0xFFFFFFFF:
            name = "transaction_digest"
            code = f"fn {name}() -> u256 {{ jet::sig_all_hash() }}"
        else:
            # Preserve site separation on the native transaction digest for
            # any input/output shape (including an annex).
            name = f"at_signature_site_{site}"
            tag = sha256(b"RegisterScript/SignatureSite").hexdigest()
            code = f"""fn {name}() -> u256 {{
    let ctx: Ctx8 = jet::sha_256_ctx_8_add_32(jet::sha_256_ctx_8_init(), 0x{tag});
    let ctx: Ctx8 = jet::sha_256_ctx_8_add_32(ctx, 0x{tag});
    let ctx: Ctx8 = jet::sha_256_ctx_8_add_32(ctx, jet::sig_all_hash());
    let ctx: Ctx8 = jet::sha_256_ctx_8_add_4(ctx, 0x{site.to_bytes(4, "little").hex()});
    jet::sha_256_ctx_8_finalize(ctx)
}}"""
        b.library.raw(name, gsr_sighash(site), code)
        return b.call(name, [], 32)

    # The covenant explicitly reconstructs BIP341 bytes. Simplicity's own
    # sig_all_hash uses a different transcript. Open the short scripts against
    # Bitcoin's script-hash jets and build the wire digest for this tx shape.
    name = f"tap_sighash_{site}"
    f = Body(b.library, name)

    def jet(stem, width, expr):
        return f.emit(stem, width, [], "", expr)

    lengths = script_lengths(fixture["context"])
    f.require(equal(f, jet("inputs", 4, "jet::num_inputs()"), uint(1, 4)))
    f.require(equal(f, jet("outputs", 4, "jet::num_outputs()"), uint(len(lengths), 4)))
    f.require(jet("no_annex", "bool", "is_none::<u256>(jet::current_annex_hash())"))
    version = reverse(f, jet("version", 4, "jet::version()"))
    lock = reverse(f, jet("lock_time", 4, "jet::lock_time()"))
    # The outpoint jet returns the transaction ID in serialized byte order.
    out = jet("outpoint", "(u256, u32)", "jet::current_prev_outpoint()")
    txid = f.emit("txid", 32, [out], "", f"{{ let (id, _): (u256, u32) = {out.name}; id }}")
    index = f.emit("vout", 4, [out], "", f"{{ let (_, n): (u256, u32) = {out.name}; n }}")
    prevouts = digest(f, [txid, reverse(f, index)])
    amounts = digest(f, [reverse(f, jet("spent_value", 8, "jet::current_value()"))])

    def open_script(label, width, expected):
        v = f.witness(width, label)
        f.require(equal(f, digest(f, [v]), jet("script_hash", 32, expected)))
        return [uint(width, 1), v]

    spent_len = len(bytes.fromhex(fixture["context"]["spentScriptHex"]))
    scripts = digest(f, open_script("spent_script", spent_len, "jet::current_script_hash()"))
    sequences = digest(f, [reverse(f, jet("sequence", 4, "jet::current_sequence()"))])
    outputs = []
    for i, n in enumerate(lengths):
        outputs.append(reverse(f, jet("value", 8, f"unwrap(jet::output_value({i}))")))
        outputs.extend(open_script(f"output_script_{i}", n, f"unwrap(jet::output_script_hash({i}))"))
    outs = digest(f, outputs)
    tag = literal(sha256(b"TapSighash").digest())
    leaf = jet("leaf", 32, "jet::tapleaf_hash()")
    final = digest(
        f,
        [
            tag,
            tag,
            literal(bytes(2)),
            version,
            lock,
            prevouts,
            amounts,
            scripts,
            sequences,
            outs,
            uint(2, 1),
            uint(0, 4),
            leaf,
            uint(0, 1),
            literal(site.to_bytes(4, "little")),
        ],
    )
    _, sim = f.finish(final)
    b.library.raw(name, gsr_sighash(site), sim)
    openings = ", ".join(f"witness::{v.name.upper()}_{site}" for v in f.inputs)
    return b.emit("sighash", 32, [], "@" + name, f"{name}({openings})")


def gsr_sighash(site):
    tag = sha256(b"TapSighash").hexdigest()
    return f"""0x{tag}{tag}0000
0x000700000000 OP_TX OP_CAT                      # version and locktime
0x000100200300 OP_TX OP_SHA256 OP_CAT            # all outpoints
0x000100200400 OP_TX OP_SHA256 OP_CAT            # spent amounts
0x000100200800 OP_TX OP_SHA256 OP_CAT            # serialized spent scripts
0x000100202000 OP_TX OP_SHA256 OP_CAT            # sequences
0x000100020003 OP_TX OP_SHA256 OP_CAT            # serialized outputs
0x000002000000 OP_TX OP_SIZE OP_0NOTEQUAL OP_IF
    OP_DROP 0x03 OP_CAT 0x000101000000 OP_TX OP_CAT
    0x000102000000 OP_TX OP_SHA256 OP_CAT         # CompactSize-prefixed annex
OP_ELSE
    OP_DROP 0x02 OP_CAT 0x000101000000 OP_TX OP_CAT
OP_ENDIF
0x000008000000 OP_TX OP_CAT 0x00{site.to_bytes(4, "little").hex()} OP_CAT OP_SHA256"""


def timelock(b, mode, amount):
    n = int.from_bytes(amount.data, "little")
    if mode.startswith("REL"):
        operand = n | (1 << 22 if mode == "REL_TIME512" else 0)
        script = f"{number(operand)} OP_CHECKSEQUENCEVERIFY OP_DROP"
        jet = "check_lock_duration" if mode == "REL_TIME512" else "check_lock_distance"
        # At zero these jets also succeed for a disabled or mismatched lock.
        if n:
            expr = f"jet::{jet}({n})"
        else:
            expr = ("{ assert!(jet::le_32(2, jet::version())); "
                    f"assert!(jet::eq_32(jet::and_32(jet::current_sequence(), 0x80400000), {operand})); }}")
    else:
        script = f"{number(n)} OP_CHECKLOCKTIMEVERIFY OP_DROP"
        expr = f"""{{ let lock: u32 = jet::lock_time();
        assert!(jet::lt_32(jet::current_sequence(), 0xffffffff));
        {("assert!(jet::lt_32(lock, 500000000));" if mode == "ABS_HEIGHT" else "")}
        assert!(jet::le_32({n}, lock)); }}"""
    b.emit("lock", None, [], script, expr)
