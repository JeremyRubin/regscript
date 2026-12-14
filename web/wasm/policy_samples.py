"""Replay each signed path in the Register Script and curve BIP tables."""

from hashlib import new as new_hash, sha256
import json

from sample_common import DEMO, recorded_annex, signed_sample, vector

from curves.curve_registry import SECP256K1
from curves.fixture_signer import bip340
from curves.run import inputs
from fips205_spend import SIBLING_HASH, make_p2mr_transaction
from policy_spends import transaction
from register_deque import BankOp, bank_op, call_routine, deque_program
from register_fips205 import byte, emit, static_repeat
from register_vm import Op, PolicyOp, DEQUE_LEAF_VERSION, policy_const, policy_op


def samples():
    # The historical Lean example uses the same HASH160 spending rule.
    secret = (1).to_bytes(32, "big")
    key = bip340.pubkey_gen(secret)
    commitment = new_hash("ripemd160", sha256(key).digest()).digest()
    program = (policy_op(PolicyOp.LOADCURVE, 0, 0, SECP256K1)
               + emit(Op.READ, 0, 32) + emit(Op.READ, 1, 64)
               + policy_op(PolicyOp.HASH160, 2, 0)
               + emit(Op.VERIFY_EQUAL, 2, 0xff, len(commitment), *commitment)
               + emit(Op.SIGHASH, 3, 0) + policy_op(PolicyOp.BIP340SCHNORR, 4, 0, 1, 3)
               + policy_op(PolicyOp.VERIFY, 0, 4))
    program = deque_program([], program)
    for name, sibling in (("signed-key-hash", SIBLING_HASH), ("signed-key-hash-depth-zero", None)):
        tx = make_p2mr_transaction(program, bytes([0x50, 1, 2]), leaf_version=DEQUE_LEAF_VERSION,
                                   sibling_hash=sibling)
        sig = bip340.schnorr_sign(tx.context.digest(program, 0xffffffff), secret, bytes(32))
        yield name, signed_sample({}, program, key + sig, tx, 241)

    secret = (3).to_bytes(32, "big")
    prefix = policy_op(PolicyOp.LOADCURVE, 0, 0, SECP256K1) + policy_const(0, bip340.pubkey_gen(secret))

    def verify_signature(reg):
        return (emit(Op.SIGHASH, 3, 0) + policy_op(PolicyOp.BIP340SCHNORR, 4, 0, reg, 3)
                + policy_op(PolicyOp.VERIFY, 0, 4))

    # Fill the two slots with the committed keys, then verify in insertion order.
    secrets = [(n).to_bytes(32, "big") for n in (1, 3)]
    keys = b"".join(policy_const(0, bip340.pubkey_gen(sk)) + bank_op(BankOp.PUSH, 0, 0)
                    for sk in secrets)
    body = bank_op(BankOp.POPFRONT, 0, 0) + emit(Op.READ, 2, 64) + verify_signature(2)
    main = policy_op(PolicyOp.LOADCURVE, 0, 0, SECP256K1) + keys + call_routine(0) * 2
    program = deque_program([(32, 2)], main, routines=[body])
    tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
    digest = tx.context.digest(program, 0xffffffff)
    stream = b"".join(bip340.schnorr_sign(digest, sk, bytes(32)) for sk in secrets)
    yield "routine-two-signatures", signed_sample({}, program, stream, tx, None)

    loop = static_repeat(2, policy_op(PolicyOp.SIGSITE, 0, 0xff),
                         emit(Op.READ, 2, 64), verify_signature(2))
    restore = (policy_op(PolicyOp.SIGSITE, 0, 0xfe, 1) + emit(Op.READ, 2, 64) + verify_signature(2)
               + policy_op(PolicyOp.SIGSITE, 0, byte(9)) + emit(Op.READ, 5, 64) + verify_signature(5)
               + policy_op(PolicyOp.SIGSITE, 0, 1) + verify_signature(2))
    for name, code, sites in (("signature-sites", loop, (2, 7)), ("signature-site-restore", restore, (2, 9))):
        program = deque_program([], prefix + code)
        tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION)
        stream = b"".join(bip340.schnorr_sign(tx.context.digest(program, site), secret, bytes(32))
                          for site in sites)
        yield name, signed_sample({}, program, stream, tx, None)

    # The policy tests generate fresh signing keys. Their public programs and
    # accepted witnesses are recorded so a Pages build only needs verification.
    for name, record in vector("register_policy_deque_spends").items():
        program = bytes.fromhex(record["program_hex"])
        stream = bytes.fromhex(record["stream_hex"])
        tx = transaction(program, record["lock_time"], record["sequence"])
        data = signed_sample(record, program, stream, tx, record["work"])
        assert data["expected"]["witnessBytes"] == record["witness_bytes"]
        yield name, data

    receipts = {}
    for filename in ("receipts.json", "named_receipts.json"):
        receipts.update(json.loads((DEMO / "curves" / filename).read_text()))
    for name, profile in (("p521", "default-p521"), ("p521-named", "named-p521"),
                          ("secp256k1", "named-secp256k1"), ("secp256k1-explicit", "explicit-secp256k1"),
                          ("p521-explicit", "p521"), ("finney384-explicit", "finney384")):
        curve, public, body, _, secret = inputs(profile)
        program = deque_program([], body)
        tx = make_p2mr_transaction(program, recorded_annex(receipts[profile]), leaf_version=DEQUE_LEAF_VERSION,
                                   output_scriptpubkey=None)
        digest = tx.context.digest(program, 0xffffffff)
        signature = curve.sign(secret, digest)
        assert curve.verify(public, digest, signature)
        yield name, signed_sample({}, program, signature, tx, None)
