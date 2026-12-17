"""Signed Register Script examples of Lightning's offered HTLC spending paths."""

from hashlib import sha256

from sample_common import branch, signed_sample, spending_tx, txout

from curves.curve_registry import SECP256K1
from curves.fixture_signer import bip340
from p2mr_hybrid_signatures import tapleaf
from register_deque import deque_program
from register_fips205 import BYTE_UNITS, INDEX_BY_ITERATION, LITERAL, emit, static_repeat
from register_policy import TimelockMode
from register_vm import Op, PolicyOp, policy_const, policy_op, timelock
from script_vm import encode_script_num


EXPIRY = 900_000
SELF_DELAY = 144

# Public, fixture-only keys, in the order signatures are read by the timeout.
REMOTE_HTLC, LOCAL_HTLC, LOCAL_DELAYED, REVOCATION = (n.to_bytes(32, "big") for n in range(1, 5))
PREIMAGE = sha256(b"Register Script Lightning playground preimage").digest()


def signature_digest(dst):
    return policy_op(PolicyOp.LOADCURVE, 0, 0, SECP256K1) + emit(Op.SIGHASH, dst, 0)


def signature_check(dst, public, signature, digest):
    # BIP340SCHNORR returns a canonical boolean. Compare it directly with 01.
    return (emit(Op.READ, signature, 64)
            + policy_op(PolicyOp.BIP340SCHNORR, dst, public, signature, digest)
            + emit(Op.VERIFY_EQUAL, dst, 0x11))


def signature_leaf(public_key):
    return signature_digest(1) + policy_const(2, public_key) + signature_check(2, 2, 0, 1)


def with_timelock(mode, amount, program):
    return policy_const(0, encode_script_num(amount)) + timelock(mode, 0) + program


def sample(code, tx, *secrets, prefix=b""):
    digest = tx.context.digest(code, 0xffffffff)
    stream = prefix + b"".join(bip340.schnorr_sign(digest, secret, bytes(32)) for secret in secrets)
    return signed_sample({}, code, stream, tx, None)


def samples():
    remote_key, local_key, delayed_key, revocation_key = map(
        bip340.pubkey_gen, (REMOTE_HTLC, LOCAL_HTLC, LOCAL_DELAYED, REVOCATION))
    hashlock = (emit(Op.READ, 0, 32) + emit(Op.HASH, 0, 32, 1, 0)
                + emit(Op.VERIFY_EQUAL, 0, LITERAL, 32) + sha256(PREIMAGE).digest())
    success = hashlock + signature_digest(1) + policy_const(0, remote_key) + signature_check(0, 0, 2, 1)

    # Store both keys in the leaf and use one loop body to check both signatures.
    keys = 1
    checks = static_repeat(
        2, emit(Op.SLICE, 2, BYTE_UNITS | INDEX_BY_ITERATION | keys, 0, 32, 32),
        signature_check(0, 2, 0, 3),
    )
    timeout = with_timelock(TimelockMode.ABS_HEIGHT, EXPIRY,
                            signature_digest(3) + policy_const(keys, remote_key + local_key) + checks)
    revoke = signature_leaf(revocation_key)
    delayed = with_timelock(TimelockMode.REL_BLOCKS, SELF_DELAY, signature_leaf(delayed_key))

    success, timeout, revoke, delayed = (deque_program([], body) for body in (success, timeout, revoke, delayed))

    # BOLT 3's offered HTLC paths share one commitment output. In this
    # Register Script adaptation the absolute lock is enforced in the leaf
    # as well as committed by both timeout signatures.
    success_hash, timeout_hash, revoke_hash = map(tapleaf, (success, timeout, revoke))
    offered_paths = branch(success_hash, revoke_hash)
    commitment_outpoint = sha256(b"Register Script Lightning commitment fixture").digest() + bytes(4)
    commitment_amount = 100_000

    second_stage_root = branch(tapleaf(delayed), revoke_hash)
    timeout_amount = 98_000
    timeout_output = txout(timeout_amount, b"\x52\x20" + second_stage_root)
    receiver_output = txout(99_000, b"\x51\x20" + remote_key)
    timeout_tx = spending_tx(timeout, (offered_paths,), commitment_outpoint, commitment_amount,
                             timeout_output, lock_time=EXPIRY, sequence=0)

    success_tx = spending_tx(success, (revoke_hash, timeout_hash), commitment_outpoint,
                             commitment_amount, receiver_output)
    revoke_tx = spending_tx(revoke, (success_hash, timeout_hash), commitment_outpoint,
                            commitment_amount, receiver_output)
    yield "lightning-htlc-success", sample(success, success_tx, REMOTE_HTLC, prefix=PREIMAGE)
    yield "lightning-htlc-timeout", sample(timeout, timeout_tx, REMOTE_HTLC, LOCAL_HTLC)
    yield "lightning-htlc-revocation", sample(revoke, revoke_tx, REVOCATION)

    # Spend actual output zero of the timeout transaction. Outpoints use the
    # double SHA-256 of the stripped serialization in wire byte order.
    timeout_outpoint = sha256(sha256(timeout_tx.serialize()).digest()).digest() + bytes(4)
    local_output = txout(97_000, b"\x51\x20" + delayed_key)
    penalty_output = txout(97_000, b"\x51\x20" + remote_key)
    delayed_tx = spending_tx(delayed, (revoke_hash,), timeout_outpoint, timeout_amount,
                             local_output, sequence=SELF_DELAY)
    penalty_tx = spending_tx(revoke, (tapleaf(delayed),), timeout_outpoint, timeout_amount,
                             penalty_output)
    yield "lightning-delayed-sweep", sample(delayed, delayed_tx, LOCAL_DELAYED)
    yield "lightning-timeout-penalty", sample(revoke, penalty_tx, REVOCATION)
