"""Packed SHRINCS stateful and stateless transaction verifiers."""

from register_encoding import (
    Reduction, branch, constant, digits as digits_of, hash_segments, reduce_bytes, slice_value, verify_equal, zeros,
)
from register_fips205 import ITERATION, NEXT_ITEM, Reg, byte, emit, static_repeat
from register_vm import STACK_DEST, Op, hash_widths, stack_items
from shrincs_gsr import CONTEXT, FXMSS_TREE, WOTS_CHAIN, WOTS_GRIND, WOTS_PK


def _constant_sum(digits, total):
    """The 16-byte grind hash selects 32 radix-16 digits summing to 240."""
    return b"".join((
        digits_of(digits, digits, 0, 4, 32),
        reduce_bytes(Reduction.L1, total, digits, 0, 1, broadcast=True),
        verify_equal(total, bytes([240])),
    ))


def _recover_tips(digits, digit, state, chain_prefix):
    # The loop ordinal supplies the low byte of the four-byte chain index.
    # CHAIN supplies the entire four-byte step index, then truncates to 16 bytes.
    return static_repeat(32,
        slice_value(digit, digits, 0, 1, 1, byte_units=True, indexed=True),
        emit(Op.READ, state, 16),
        emit(Op.CHAIN, STACK_DEST, state, digit, 15, hash_widths(4, 16),
             2, chain_prefix, ITERATION))


def stateful_program(public_key):
    """Check stateful BXMSS-8 on a 32-byte message, derived via SIGHASH_DEFAULT."""
    if len(public_key) != 48:
        raise ValueError("invalid SHRINCS public key size")

    seed, padded, sf_root, binding, msg, height, randomizer, index = range(8)
    prefix, chain_prefix, counter, node, domain, digits, digit = range(8, 15)
    # The randomizer register is free by the time the path begins.
    children = b"".join((
        emit(Op.READ, randomizer, 16), slice_value(digit, index, 7, 1, 8),
        branch(digit, emit(Op.JOIN, randomizer, 2, randomizer, node),
               emit(Op.JOIN, randomizer, 2, node, randomizer))))
    return b"".join((
        constant(seed, public_key[:16]),
        constant(sf_root, public_key[32:]),
        constant(binding, bytes([0, len(CONTEXT)]) + CONTEXT + public_key[16:32]),
        emit(Op.JOIN, padded, 2, seed, zeros(48)),
        emit(Op.SIGHASH, msg, 0),
        # Depth 8 makes the serialized leaf index exactly one byte. Header 247 is required.
        emit(Op.READ, height, 1),
        verify_equal(height, bytes([247])),
        emit(Op.READ, randomizer, 16),
        emit(Op.READ, index, 1),
        emit(Op.JOIN, prefix, 3, height, zeros(7), index),
        # H_msg_sf uses the unpadded public seed and the first nine address bytes twice.
        hash_segments(digits, 32, randomizer, seed, sf_root, prefix, binding, msg),
        hash_segments(digits, 32, randomizer, seed, digits, prefix),
        emit(Op.JOIN, prefix, 2, padded, prefix),
        emit(Op.READ, counter, 2),
        constant(domain, bytes([WOTS_GRIND])),
        hash_segments(digits, 16, prefix, domain, digits, zeros(8), counter),
        _constant_sum(digits, digit),
        constant(domain, bytes([WOTS_CHAIN])),
        emit(Op.JOIN, chain_prefix, 3, prefix, domain, zeros(7)),
        _recover_tips(digits, digit, node, chain_prefix),
        constant(domain, bytes([WOTS_PK])),
        hash_segments(node, 16, prefix, domain, zeros(12), stack_items(32)),
        constant(domain, bytes([FXMSS_TREE])),
        constant(counter, bytes([31])),
        # Parent height is 248 + ordinal. Hash the children in index order.
        # The type byte follows the parent index in an FXMSS address, so generic
        # hashing spells out the complete address at each level.
        static_repeat(8,
            children,
            slice_value(index, index, 0, 7, 1),
            emit(Op.JOIN_BITS, height, counter, ITERATION, 3, 1),
            hash_segments(node, 16, padded, height, zeros(7), index,
                 domain, zeros(12), randomizer)),
        verify_equal(node, sf_root),
    ))


def stateless_program(public_key):
    """Check the 5,777-byte stateless signature with its mandatory ff indicator."""
    if len(public_key) != 48:
        raise ValueError("expected a 48-byte SHRINCS public key")
    seed, stateless_root, stateful_root = public_key[:16], public_key[16:32], public_key[32:]
    header = seed + stateless_root + bytes((0, len(CONTEXT))) + CONTEXT + stateful_root
    r = Reg
    widths = hash_widths(4, 16)
    message = emit(Op.SIGHASH, r.SIGHASH, 0)

    # H_msg_sl selects ten 13-bit FORS indices, a 36-bit tree index and
    # a nine-bit leaf index. The FORS, tree and leaf fields start on byte boundaries.
    challenge = b"".join((
        constant(r.HEADER, header),
        slice_value(r.SEED, r.HEADER, 0, 16, 16, byte_units=True),
        slice_value(r.PUBLIC_ROOT, r.HEADER, 16, 16, 16, byte_units=True),
        emit(Op.JOIN, r.PADDED_SEED, 2, r.SEED, zeros(48)),
        message,
        emit(Op.READ, r.METADATA, 1),
        verify_equal(r.METADATA, bytes([0xff])),
        emit(Op.READ, r.R, 16),
        hash_segments(r.INNER, 32, r.R, r.HEADER, r.SIGHASH),
        hash_segments(r.DIGEST, 24, r.R, r.SEED, r.INNER, zeros(4)),
        slice_value(r.TREE, r.DIGEST, 140, 36, 8),
        slice_value(r.KEYPAIR, r.DIGEST, 183, 9, 4),
    ))

    fors = b"".join((
        emit(Op.JOIN, r.PREFIX, 5, r.PADDED_SEED, byte(0), r.TREE, byte(3), r.KEYPAIR),
        static_repeat(10,
            slice_value(r.INDICES, r.DIGEST, 0, 13, 2, indexed=True),
            emit(Op.JOIN_BITS, r.INDICES, ITERATION, r.INDICES, 13, 4),
            emit(Op.PATH, STACK_DEST, r.PREFIX, r.INDICES, 0x80 | 13, widths, NEXT_ITEM)),
        hash_segments(r.NODE, 16, r.PADDED_SEED, byte(0), r.TREE, byte(4), r.KEYPAIR, zeros(8), stack_items(10)),
    ))

    # WOTS-TW has 32 nibbles and three checksum nibbles. Each endpoint
    # goes on the result stack until all 35 can be hashed in wire order.
    wots = static_repeat(35,
        slice_value(r.METADATA, r.INDICES, 0, 1, 1, byte_units=True, indexed=True),
        emit(Op.READ, r.R, 16),
        emit(Op.CHAIN, STACK_DEST, r.R, r.METADATA, 15, widths, 2, r.PREFIX, ITERATION))
    hypertree = static_repeat(5,
        emit(Op.JOIN, r.PREFIX, 6,
             r.PADDED_SEED, ITERATION, r.TREE, byte(0), r.KEYPAIR, zeros(3)),
        digits_of(r.INDICES, r.NODE, 0, 4, 32),
        reduce_bytes(Reduction.L1, r.METADATA, r.INDICES, 15, 2, broadcast=True),
        digits_of(r.METADATA, r.METADATA, 4, 4, 3),
        emit(Op.JOIN, r.INDICES, 2, r.INDICES, r.METADATA),
        wots,
        hash_segments(r.NODE, 16, r.PADDED_SEED, ITERATION, r.TREE, byte(1), r.KEYPAIR, zeros(8), stack_items(35)),
        emit(Op.JOIN, r.PREFIX, 5, r.PADDED_SEED, ITERATION, r.TREE, byte(2), zeros(4)),
        emit(Op.PATH, r.NODE, r.PREFIX, r.KEYPAIR, 9, widths, r.NODE),
        slice_value(r.KEYPAIR, r.TREE, 55, 9, 4),
        slice_value(r.TREE, r.TREE, 0, 55, 8))
    return challenge + fors + hypertree + verify_equal(r.NODE, r.PUBLIC_ROOT)
