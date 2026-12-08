"""Replay each signed path in the Register Script and curve BIP tables."""

from dataclasses import replace
from hashlib import sha256
import json

from sample_common import DEMO, recorded_annex, signed_sample, vector

from curves.curve_registry import P521, REGISTRY, SECP256K1
from curves.fixture_signer import bip340
from curves.run import compile_program, descriptor
from fips205_spend import make_p2mr_transaction
from register_fips205 import emit, static_repeat
from register_vm import Op, PolicyOp, STACK_LEAF_VERSION, policy_const, policy_op


def samples():
    secret = (3).to_bytes(32, "big")
    program = (policy_op(PolicyOp.LOADCURVE, 0, 0, SECP256K1)
               + policy_const(0, bip340.pubkey_gen(secret))
               + static_repeat(2, policy_op(PolicyOp.SIGSITE, 0, 0xff), emit(Op.READ, 2, 64),
                               emit(Op.SIGHASH, 3, 0), policy_op(PolicyOp.BIP340SCHNORR, 4, 0, 2, 3),
                               policy_op(PolicyOp.VERIFY, 0, 4)))
    tx = make_p2mr_transaction(program, leaf_version=STACK_LEAF_VERSION)
    stream = b"".join(bip340.schnorr_sign(tx.context.digest(program, site), secret, bytes(32))
                      for site in (2, 7))
    yield "signature-sites", signed_sample({}, program, stream, tx, None)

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
