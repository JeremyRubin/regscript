"""Signed Register Script examples of Lightning's offered HTLC spending paths."""

from hashlib import sha256

from sample_common import signed_sample

from curves.curve_registry import SECP256K1
from curves.fixture_signer import bip340
from fips205_spend import P2mrTransaction
from inline_repeat import compact_size
from p2mr_hybrid_signatures import tapleaf
from register_fips205 import LITERAL, emit
from register_policy import TimelockMode
from register_vm import Op, PolicyOp, STACK_LEAF_VERSION, policy_const, policy_op, timelock
from script_vm import SighashContext, encode_script_num, tagged_hash


EXPIRY = 900_000
SELF_DELAY = 144

# Public, fixture-only keys, in the order signatures are read by the timeout.
REMOTE_HTLC, LOCAL_HTLC, LOCAL_DELAYED, REVOCATION = (n.to_bytes(32, "big") for n in range(1, 5))
PREIMAGE = sha256(b"Register Script Lightning playground preimage").digest()


def signature_checks(*secrets):
    """Read one signature per committed key and verify each over the same digest."""
    digest, public, signature, valid = range(4)
    checks = [
        policy_op(PolicyOp.LOADCURVE, 0, 0, SECP256K1),
        emit(Op.SIGHASH, digest, 0),
    ]
    for secret in secrets:
        checks.extend((
            policy_const(public, bip340.pubkey_gen(secret)),
            emit(Op.READ, signature, 64),
            policy_op(PolicyOp.BIP340SCHNORR, valid, public, signature, digest),
            policy_op(PolicyOp.VERIFY, 0, valid),
        ))
    return b"".join(checks)


def with_timelock(mode, amount, program):
    return policy_const(0, encode_script_num(amount)) + timelock(mode, 0) + program


def branch(left, right):
    return tagged_hash(b"TapBranch", b"".join(sorted((left, right))))


def spending_tx(code, path, outpoint, amount, output, *, lock_time=0, sequence=0xfffffffd):
    root = tapleaf(code)
    for sibling in path:
        root = branch(root, sibling)
    spent = b"\x52\x20" + root
    control = bytes([STACK_LEAF_VERSION | 1]) + b"".join(path)
    seq = sequence.to_bytes(4, "little")
    output_hash = sha256(output).digest()
    context = SighashContext(
        2, lock_time, sha256(outpoint).digest(), sha256(amount.to_bytes(8, "little")).digest(),
        sha256(compact_size(len(spent)) + spent).digest(), sha256(seq).digest(),
        output_hash, 0, STACK_LEAF_VERSION,
        input_outpoint=outpoint, input_amount=amount, input_scriptpubkey=spent,
        input_sequence=seq, sha_single_output=output_hash,
    )
    return P2mrTransaction(context, control, root, output)


def txout(amount, script):
    return amount.to_bytes(8, "little") + compact_size(len(script)) + script


def sample(code, tx, *secrets, prefix=b""):
    digest = tx.context.digest(code, 0xffffffff)
    stream = prefix + b"".join(bip340.schnorr_sign(digest, secret, bytes(32)) for secret in secrets)
    return signed_sample({}, code, stream, tx, None)


def samples():
    hashlock = (emit(Op.READ, 0, 32) + emit(Op.HASH, 0, 32, 1, 0)
                + emit(Op.VERIFY_EQUAL, 0, LITERAL, 32) + sha256(PREIMAGE).digest())
    success = hashlock + signature_checks(REMOTE_HTLC)
    timeout = with_timelock(TimelockMode.ABS_HEIGHT, EXPIRY, signature_checks(REMOTE_HTLC, LOCAL_HTLC))
    revoke = signature_checks(REVOCATION)
    delayed = with_timelock(TimelockMode.REL_BLOCKS, SELF_DELAY, signature_checks(LOCAL_DELAYED))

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
    receiver_output = txout(99_000, b"\x51\x20" + bip340.pubkey_gen(REMOTE_HTLC))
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
    local_output = txout(97_000, b"\x51\x20" + bip340.pubkey_gen(LOCAL_DELAYED))
    penalty_output = txout(97_000, b"\x51\x20" + bip340.pubkey_gen(REMOTE_HTLC))
    delayed_tx = spending_tx(delayed, (revoke_hash,), timeout_outpoint, timeout_amount,
                             local_output, sequence=SELF_DELAY)
    penalty_tx = spending_tx(revoke, (tapleaf(delayed),), timeout_outpoint, timeout_amount,
                             penalty_output)
    yield "lightning-delayed-sweep", sample(delayed, delayed_tx, LOCAL_DELAYED)
    yield "lightning-timeout-penalty", sample(revoke, penalty_tx, REVOCATION)
