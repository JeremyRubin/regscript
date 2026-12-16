"""Bind the comparison to the current transaction in each target language."""

from hashlib import sha256

from source import number


def sighash(b, site):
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
