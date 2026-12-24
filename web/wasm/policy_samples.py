"""Replay each signed path in the Register Script and curve BIP tables."""

from hashlib import sha256
from pathlib import Path

from sample_common import assemble_program, signed_sample, vector

from curves.curve_registry import SECP256K1
from curves.fixture_signer import bip340
from curves.run import deque_spend
from fips205_spend import SIBLING_HASH, make_p2mr_transaction
from policy_spends import transaction
from register_deque import BankOp, Routine, bank_op, call_routine, deque_program
from register_encoding import constant, hash_segments, load_builtin_curve, verify, verify_equal
from register_fips205 import emit
from register_vm import Op, PolicyOp, DEQUE_LEAF_VERSION, policy_op


def samples():
    secret = (1).to_bytes(32, "big")
    key = bip340.pubkey_gen(secret)
    commitment = sha256(key).digest()[:20]
    program = (load_builtin_curve(SECP256K1)
               + emit(Op.READ, 0, 32) + emit(Op.READ, 1, 64)
               + hash_segments(2, len(commitment), 0)
               + verify_equal(2, commitment)
               + emit(Op.SIGHASH, 3, 0) + policy_op(PolicyOp.BIP340SCHNORR, 4, 0, 1, 3)
               + verify(4))
    program = deque_program([], program)
    for name, sibling in (("signed-key-hash", SIBLING_HASH), ("signed-key-hash-depth-zero", None)):
        tx = make_p2mr_transaction(program, bytes([0x50, 1, 2]), leaf_version=DEQUE_LEAF_VERSION,
                                   sibling_hash=sibling)
        sig = bip340.schnorr_sign(tx.context.digest(program, 0xffffffff), secret, bytes(32))
        yield name, signed_sample({}, program, key + sig, tx, 240 + (len(program) + 7) // 8)

    secret = (3).to_bytes(32, "big")
    prefix = load_builtin_curve(SECP256K1) + constant(0, bip340.pubkey_gen(secret))

    def verify_signature(reg, flag=0):
        return (emit(Op.SIGHASH, 3, flag) + policy_op(PolicyOp.BIP340SCHNORR, 4, 0, reg, 3)
                + verify(4))

    # Fill the two slots with the committed keys, then verify in insertion order.
    secrets = [(n).to_bytes(32, "big") for n in (1, 3)]
    keys = b"".join(constant(0, bip340.pubkey_gen(sk)) + bank_op(BankOp.PUSH, 0, 0)
                    for sk in secrets)
    body = bank_op(BankOp.POPFRONT, 0, 0) + emit(Op.READ, 2, 64) + verify_signature(2)
    main = load_builtin_curve(SECP256K1) + keys + call_routine(0) * 2
    program = deque_program([(32, 2)], main, routines=[Routine(body)])
    tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
    digest = tx.context.digest(program, 0xffffffff)
    stream = b"".join(bip340.schnorr_sign(digest, sk, bytes(32)) for sk in secrets)
    yield "routine-two-signatures", signed_sample({}, program, stream, tx, None)

    check = emit(Op.READ, 2, 64) + verify_signature(2, 0x40)
    program = deque_program([], prefix + check * 2)
    tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION)
    first = len(program) - 2 * len(check) + len(emit(Op.READ, 2, 64))
    stream = b"".join(bip340.schnorr_sign(tx.context.digest(program, pos), secret, bytes(32))
                      for pos in (first, first + len(check)))
    yield "signature-sites", signed_sample({}, program, stream, tx, None)

    source = Path(__file__).with_name("signature-labels.reg").read_text()
    program = assemble_program(source)
    tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION)
    digest = tx.context.digest(program, 0xffffffff)
    messages = [sha256(b"RS/role/v1" + role + digest).digest() for role in (b"\x01", b"\x02")]
    stream = b"".join(bip340.schnorr_sign(message, secret, bytes(32)) for message in messages)
    labels = signed_sample({}, program, stream, tx, 494)
    assert labels["expected"]["dispatches"] == 17
    yield "signature-labels", dict(labels, assembly=source)

    # The policy tests generate fresh signing keys. Their public programs and
    # accepted witnesses are recorded so a Pages build only needs verification.
    for name, record in vector("register_policy_deque_spends").items():
        program = bytes.fromhex(record["program_hex"])
        stream = bytes.fromhex(record["stream_hex"])
        tx = transaction(program, record["lock_time"], record["sequence"])
        data = signed_sample(record, program, stream, tx, record["work"])
        assert data["expected"]["witnessBytes"] == record["witness_bytes"]
        yield name, data

    for name, profile in (("p521", "default-p521"), ("p521-named", "named-p521"),
                          ("secp256k1", "named-secp256k1"), ("secp256k1-explicit", "explicit-secp256k1"),
                          ("p521-explicit", "p521"), ("finney384-explicit", "finney384")):
        program, signature, tx = deque_spend(profile)
        yield name, signed_sample({}, program, signature, tx, None)
