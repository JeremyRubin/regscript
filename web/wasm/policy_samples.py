"""Replay each signed path in the Register Script and curve BIP tables."""

from dataclasses import replace
from hashlib import new as new_hash, sha256
import json

from sample_common import DEMO, recorded_annex, signed_sample, vector

from curves.curve_registry import P521, REGISTRY, SECP256K1
from curves.fixture_signer import bip340
from curves.run import compile_program, descriptor
from fips205_spend import SIBLING_HASH, make_p2mr_transaction
from register_fips205 import byte, emit, static_repeat
from register_vm import Op, PolicyOp, ROUTINE_LEAF_VERSION, STACK_LEAF_VERSION, policy_const, policy_op


def samples():
    # The signed input in RegScript.Conformance opens this HASH160 template.
    secret = (1).to_bytes(32, "big")
    key = bip340.pubkey_gen(secret)
    commitment = new_hash("ripemd160", sha256(key).digest()).digest()
    program = (policy_op(PolicyOp.LOADCURVE, 0, 0, SECP256K1)
               + emit(Op.READ, 0, 32) + emit(Op.READ, 1, 64)
               + policy_op(PolicyOp.HASH160, 2, 0)
               + emit(Op.VERIFY_EQUAL, 2, 0xff, len(commitment), *commitment)
               + emit(Op.SIGHASH, 3, 0) + policy_op(PolicyOp.BIP340SCHNORR, 4, 0, 1, 3)
               + policy_op(PolicyOp.VERIFY, 0, 4))
    for name, sibling in (("signed-key-hash", SIBLING_HASH), ("signed-key-hash-depth-zero", None)):
        tx = make_p2mr_transaction(program, bytes([0x50, 1, 2]), leaf_version=STACK_LEAF_VERSION,
                                   sibling_hash=sibling)
        sig = bip340.schnorr_sign(tx.context.digest(program, 0xffffffff), secret, bytes(32))
        yield name, signed_sample({}, program, key + sig, tx, 241)

    secret = (3).to_bytes(32, "big")
    prefix = policy_op(PolicyOp.LOADCURVE, 0, 0, SECP256K1) + policy_const(0, bip340.pubkey_gen(secret))

    def verify_signature(reg):
        return (emit(Op.SIGHASH, 3, 0) + policy_op(PolicyOp.BIP340SCHNORR, 4, 0, reg, 3)
                + policy_op(PolicyOp.VERIFY, 0, 4))

    # Both committed keys use the same body and the default signature site.
    body = (policy_op(PolicyOp.LOADCURVE, 0, 0, SECP256K1)
            + emit(Op.READ, 2, 64) + verify_signature(2))
    table = bytes([1, 1, 0, len(body)])
    secrets = [(n).to_bytes(32, "big") for n in (1, 3)]
    calls = [bytes([2, 0, 32]) + bip340.pubkey_gen(sk) for sk in secrets]
    program = table + body + b"".join(calls)
    tx = make_p2mr_transaction(program, leaf_version=ROUTINE_LEAF_VERSION, sibling_hash=None)
    digest = tx.context.digest(program, 0xffffffff)
    stream = b"".join(bip340.schnorr_sign(digest, sk, bytes(32)) for sk in secrets)
    data = signed_sample({}, program, stream, tx, None)
    data["assembly"] = "\n".join([
        "# One definition taking a key in r0 and returning no saved results.",
        f"RAW 0x{table.hex()}", "LOADCURVE secp256k1", "READ r2 64", "SIGHASH r3 DEFAULT",
        "BIP340SCHNORR r4 r0 r2 r3", "VERIFY r4",
        "# Call the definition once for each committed public key.",
        *(f"RAW 0x{call.hex()}" for call in calls),
    ])
    yield "routine-two-signatures", data

    loop = static_repeat(2, policy_op(PolicyOp.SIGSITE, 0, 0xff),
                         emit(Op.READ, 2, 64), verify_signature(2))
    restore = (policy_op(PolicyOp.SIGSITE, 0, 0xfe, 1) + emit(Op.READ, 2, 64) + verify_signature(2)
               + policy_op(PolicyOp.SIGSITE, 0, byte(9)) + emit(Op.READ, 5, 64) + verify_signature(5)
               + policy_op(PolicyOp.SIGSITE, 0, 1) + verify_signature(2))
    for name, code, sites in (("signature-sites", loop, (2, 7)), ("signature-site-restore", restore, (2, 9))):
        program = prefix + code
        tx = make_p2mr_transaction(program, leaf_version=STACK_LEAF_VERSION)
        stream = b"".join(bip340.schnorr_sign(tx.context.digest(program, site), secret, bytes(32))
                          for site in sites)
        yield name, signed_sample({}, program, stream, tx, None)

    # The policy tests generate fresh signing keys. Their public programs and
    # accepted witnesses are recorded so a Pages build only needs verification.
    for name, record in vector("register_policy_spends").items():
        program = bytes.fromhex(record["program_hex"])
        stream = bytes.fromhex(record["stream_hex"])
        tx = make_p2mr_transaction(program, leaf_version=STACK_LEAF_VERSION)
        sequence = record["sequence"].to_bytes(4, "little")
        tx = replace(tx, context=replace(tx.context, lock_time=record["lock_time"],
                                         input_sequence=sequence, sha_sequences=sha256(sequence).digest()))
        data = signed_sample(record, program, stream, tx, record["work"])
        assert data["expected"]["witnessBytes"] == record["witness_bytes"]
        yield name, data

    receipts = {}
    for filename in ("receipts.json", "named_receipts.json"):
        receipts.update(json.loads((DEMO / "curves" / filename).read_text()))
    for name, receipt, selector in (
        ("p521", "default-p521", None),
        ("p521-named", "named-p521", P521),
        ("secp256k1", "named-secp256k1", SECP256K1),
        ("secp256k1-explicit", "explicit-secp256k1", REGISTRY[SECP256K1]),
        ("p521-explicit", "p521", descriptor("p521")),
        ("finney384-explicit", "finney384", descriptor("finney384")),
    ):
        record = receipts[receipt]
        program = compile_program(selector, bytes.fromhex(record["public_key"]))
        assert sha256(program).hexdigest() == record["program_sha256"]
        tx = make_p2mr_transaction(program, recorded_annex(record), leaf_version=STACK_LEAF_VERSION,
                                   output_scriptpubkey=None)
        assert tx.context.digest(program, 0xffffffff).hex() == record["sighash"]
        yield name, signed_sample(record, program, bytes.fromhex(record["signature"]), tx, record["work"])
