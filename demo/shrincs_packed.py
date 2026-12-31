"""Packed SHRINCS stateful and stateless transaction verifiers."""

from register_deque import BankOp, bank_op, bank_source, deque_program
from register_encoding import (
    CHAIN_WITNESS, Reduction, branch, chain_byte, constant, digits as digits_of, hash_segments,
    reduce_bytes, slice_value, verify_equal, zeros,
)
from register_fips205 import ITERATION, NEXT_ITEM, Reg, byte, emit, static_repeat
from register_policy import PolicyOp
from register_vm import STACK_DEST, Op, hash_widths, policy_op, stack_items
from shrincs_gsr import FXMSS_TREE, WOTS_CHAIN, WOTS_GRIND, WOTS_PK

# Wayscript uses eight ASCII bytes, ending in the digit zero.
CONTEXT = b"bitcoin0"
CONTEXT_PREFIX = bytes([0, len(CONTEXT)]) + CONTEXT


def _constant_sum(digits, total):
    """The 16-byte grind hash selects 32 radix-16 digits summing to 240."""
    return b"".join((
        digits_of(digits, digits, 0, 4, 32),
        reduce_bytes(Reduction.L1, total, digits, 0, 1, broadcast=True),
        verify_equal(total, bytes([240])),
    ))


def _recover_tips(count, digits, *chain_prefix):
    # The ordinal completes the four-byte chain index. CHAIN supplies the step.
    return static_repeat(count,
        emit(Op.CHAIN, STACK_DEST, CHAIN_WITNESS, chain_byte(digits), 15, hash_widths(4, 16),
             len(chain_prefix) + 1, *chain_prefix, ITERATION))


def stateful_program(public_key):
    """Check stateful BXMSS-8 on a 32-byte message, derived via SIGHASH_DEFAULT."""
    if len(public_key) != 48:
        raise ValueError("invalid SHRINCS public key size")

    padded, sf_root, height, index, prefix, counter, digits, digit, state, domain = range(10)
    top = bank_source(0, 0)

    body = b"".join((
        constant(sf_root, public_key[32:]),
        constant(STACK_DEST, bytes([WOTS_GRIND])),
        constant(height, b"\xf7"),
        emit(Op.READ, STACK_DEST, 16),
        constant(STACK_DEST, public_key[:16]),
        emit(Op.JOIN, padded, 2, top, zeros(48)),
        emit(Op.READ, index, 1),
        emit(Op.JOIN, prefix, 3, height, zeros(7), index),
        constant(STACK_DEST, CONTEXT_PREFIX + public_key[16:32]),
        emit(Op.SIGHASH, STACK_DEST, 0),
        # m0 holds WOTS_GRIND, R, seed, binding, sighash in that order.
        hash_segments(STACK_DEST, 32, bank_source(0, 3), bank_source(0, 2),
                      sf_root, prefix, stack_items(2)),
        hash_segments(STACK_DEST, 32, stack_items(3), prefix),
        emit(Op.READ, counter, 2),
        hash_segments(digits, 16, padded, prefix, stack_items(2), zeros(8), counter),
        _constant_sum(digits, digit),
        # LE64(16) supplies the chain domain 0x10 and seven zero bytes.
        policy_op(PolicyOp.SIZE, domain, zeros(WOTS_CHAIN)),
        _recover_tips(32, digits, padded, prefix, domain),
        constant(domain, bytes([WOTS_PK])),
        hash_segments(STACK_DEST, 16, padded, prefix, domain, zeros(12), stack_items(32)),
        # Only the WOTS public key remains. COUNT gives the LE64(1) mask.
        bank_op(BankOp.COUNT, 0, digits),
        constant(domain, bytes([FXMSS_TREE])),
        constant(counter, b"\xf8"),
        # Keep two copies of the node. Age zero replaces the right child,
        # age one the left. The FXMSS height is 0xf8 | i for i in 0..7.
        static_repeat(8,
            policy_op(PolicyOp.MOVE, STACK_DEST, top),
            emit(Op.READ, state, 16),
            policy_op(PolicyOp.AND, digit, index, digits),
            bank_op(BankOp.BWRITE, 0, state, 0xc0 + digit),
            slice_value(index, index, 0, 7),
            policy_op(PolicyOp.OR, height, counter, ITERATION),
            hash_segments(STACK_DEST, 16, padded, height, zeros(7), index,
                          domain, zeros(12), stack_items(2))),
        verify_equal(sf_root, top),
    ))
    return deque_program([], body)


def stateless_program(public_key):
    """Check the stateless fallback. The selected leaf implies the ff byte."""
    if len(public_key) != 48:
        raise ValueError("expected a 48-byte SHRINCS public key")

    r = Reg
    widths = hash_widths(4, 16)
    challenge = b"".join((
        emit(Op.READ, r.R, 16),
        constant(r.SEED, public_key[:16]),
        constant(r.PUBLIC_ROOT, public_key[16:32]),
        constant(STACK_DEST, CONTEXT_PREFIX + public_key[32:]),
        emit(Op.SIGHASH, STACK_DEST, 0),
        hash_segments(r.INNER, 32, r.R, r.SEED, r.PUBLIC_ROOT, stack_items(2)),
        hash_segments(r.DIGEST, 24, r.R, r.SEED, r.INNER, zeros(4)),
        slice_value(r.TREE, r.DIGEST, 140, 36, 8),
        slice_value(r.KEYPAIR, r.DIGEST, 183, 9, 4),
    ))

    fors = b"".join((
        emit(Op.JOIN, r.PREFIX, 3, r.ROOTS, byte(3), r.KEYPAIR),
        static_repeat(10,
            slice_value(r.INDICES, r.DIGEST, 0, 13, 2, indexed=True),
            emit(Op.JOIN_BITS, r.INDICES, ITERATION, r.INDICES, 13, 4),
            emit(Op.PATH, STACK_DEST, r.PREFIX, r.INDICES, 0x80 | 13, widths, NEXT_ITEM)),
        hash_segments(r.NODE, 16, r.ROOTS, byte(4), r.KEYPAIR, zeros(8), stack_items(10)),
    ))

    # FORS uses layer zero's address. Each subsequent layer starts with
    # the previous root in r.NODE and skips the FORS openings.
    hypertree = static_repeat(5,
        emit(Op.JOIN, r.ROOTS, 4, r.SEED, zeros(48), ITERATION, r.TREE),
        branch(ITERATION, b"", fors),
        digits_of(STACK_DEST, r.NODE, 0, 4, 32),
        reduce_bytes(Reduction.L1, r.METADATA, bank_source(0, 0), 15, 2, broadcast=True),
        policy_op(PolicyOp.BYTEREV, r.METADATA, r.METADATA),
        digits_of(STACK_DEST, r.METADATA, 4, 4, 3),
        emit(Op.JOIN, r.INDICES, 1, stack_items(2)),
        _recover_tips(35, r.INDICES, r.ROOTS, byte(0), r.KEYPAIR, zeros(3)),
        hash_segments(r.NODE, 16, r.ROOTS, byte(1), r.KEYPAIR, zeros(8), stack_items(35)),
        emit(Op.JOIN, r.PREFIX, 3, r.ROOTS, byte(2), zeros(4)),
        emit(Op.PATH, r.NODE, r.PREFIX, r.KEYPAIR, 9, widths, r.NODE),
        slice_value(r.KEYPAIR, r.TREE, 55, 9, 4),
        slice_value(r.TREE, r.TREE, 0, 55, 8))
    return deque_program([], challenge + hypertree + verify_equal(r.NODE, r.PUBLIC_ROOT))
