"""Compile the two SHRINCS P2MR leaves and the supplied-message GSR comparison programs."""

from register_fips205 import (
    BYTE_UNITS, INDEX_BY_ITERATION, ITERATION, LITERAL, NEXT_ITEM, Reg,
    byte, emit, static_repeat, zeros,
)
from register_policy import PolicyOp
from register_vm import STACK_DEST, Op, hash_widths, policy_const, policy_if, policy_op, stack_items


CONTEXT = b"bitcoin-tx"
WOTS_CHAIN = 16
WOTS_PK = 17
FXMSS_TREE = 18
WOTS_GRIND = 22

# The submitted SHRINCS BIP uses eight zero bytes in H_grind. The pinned
# historical GSR fixtures use four and request that width explicitly.


def _constant_sum(digits, total):
    """The 16-byte grind hash selects 32 radix-16 digits summing to 240."""
    return b"".join((
        emit(Op.DIGITS, digits, digits, 0, 4, 32),
        emit(Op.SUM_ABS, total, digits, 0, 1),
        emit(Op.VERIFY_EQUAL, total, LITERAL, 1, 240),
    ))


def _recover_tips(digits, digit, state, chain_prefix):
    # The loop ordinal supplies the low byte of the four-byte chain index.
    # CHAIN supplies the entire four-byte step index, then truncates to 16 bytes.
    return static_repeat(32,
        emit(Op.SLICE, digit, BYTE_UNITS | INDEX_BY_ITERATION | digits, 0, 1, 1),
        emit(Op.READ, state, 16),
        emit(Op.CHAIN, STACK_DEST, state, digit, 15, hash_widths(4, 16),
             2, chain_prefix, ITERATION))


def wots_program(public_seed, address_prefix, commitment, *, grind_padding=8):
    """Check stage 1 on the supplied message. Stream is message32 || signature514."""
    if len(public_seed) != 16 or len(address_prefix) != 9 or len(commitment) != 16:
        raise ValueError("invalid SHRINCS WOTS+C key, address or commitment size")

    prefix, position, grind_type, chain_prefix, pk_type, msg, counter, digits, total, digit, state = range(11)
    return b"".join((
        policy_const(prefix, public_seed),
        policy_const(position, address_prefix),
        emit(Op.JOIN, prefix, 6, prefix, zeros(15), zeros(15), zeros(15), zeros(3), position),
        policy_const(grind_type, bytes([WOTS_GRIND])),
        policy_const(chain_prefix, bytes([WOTS_CHAIN])),
        policy_const(pk_type, bytes([WOTS_PK])),
        emit(Op.READ, msg, 32),
        emit(Op.READ, counter, 2),
        emit(Op.HASH, digits, 16, 5, prefix, grind_type, msg, zeros(grind_padding), counter),
        _constant_sum(digits, total),
        emit(Op.JOIN, chain_prefix, 3, prefix, chain_prefix, zeros(7)),
        _recover_tips(digits, digit, state, chain_prefix),
        emit(Op.HASH, state, 16, 4, prefix, pk_type, zeros(12), stack_items(32)),
        emit(Op.VERIFY_EQUAL, state, LITERAL, 16) + commitment,
    ))


def stateful_program(public_key, *, witness_message=False, grind_padding=8, declared=False):
    """Check stateful BXMSS-8 on a 32-byte message, supplied or derived via SIGHASH_DEFAULT."""
    if len(public_key) != 48:
        raise ValueError("invalid SHRINCS public key size")

    seed, padded, sf_root, binding, msg, height, randomizer, index = range(8)
    prefix, chain_prefix, counter, node, domain, digits, digit = range(8, 15)
    if declared:
        # The randomizer register is free by the time the path begins.
        children = b"".join((
            emit(Op.READ, randomizer, 16), emit(Op.SLICE, digit, index, 7, 1, 1),
            policy_op(PolicyOp.TRUTH, digit, digit),
            policy_if(digit, emit(Op.JOIN, randomizer, 2, randomizer, node),
                      emit(Op.JOIN, randomizer, 2, node, randomizer))))
        child_source = randomizer
    else:
        children = b"".join((
            policy_op(PolicyOp.MOVE, STACK_DEST, node), emit(Op.READ, STACK_DEST, 16),
            emit(Op.SLICE, digit, index, 7, 1, 8), policy_op(PolicyOp.TAKE, STACK_DEST, digit)))
        child_source = stack_items(2)
    return b"".join((
        policy_const(seed, public_key[:16]),
        policy_const(sf_root, public_key[32:]),
        policy_const(binding, bytes([0, len(CONTEXT)]) + CONTEXT + public_key[16:32]),
        emit(Op.JOIN, padded, 5, seed, zeros(15), zeros(15), zeros(15), zeros(3)),
        emit(Op.READ, msg, 32) if witness_message else emit(Op.SIGHASH, msg, 0),
        # Depth 8 makes the serialized leaf index exactly one byte. Header 247 is required.
        emit(Op.READ, height, 1),
        emit(Op.VERIFY_EQUAL, height, LITERAL, 1, 247),
        emit(Op.READ, randomizer, 16),
        emit(Op.READ, index, 1),
        emit(Op.JOIN, prefix, 3, height, zeros(7), index),
        # H_msg_sf uses the unpadded public seed and the first nine address bytes twice.
        emit(Op.HASH, digits, 32, 6, randomizer, seed, sf_root, prefix, binding, msg),
        emit(Op.HASH, digits, 32, 4, randomizer, seed, digits, prefix),
        emit(Op.JOIN, prefix, 2, padded, prefix),
        emit(Op.READ, counter, 2),
        policy_const(domain, bytes([WOTS_GRIND])),
        emit(Op.HASH, digits, 16, 5, prefix, domain, digits, zeros(grind_padding), counter),
        _constant_sum(digits, digit),
        policy_const(domain, bytes([WOTS_CHAIN])),
        emit(Op.JOIN, chain_prefix, 3, prefix, domain, zeros(7)),
        _recover_tips(digits, digit, node, chain_prefix),
        policy_const(domain, bytes([WOTS_PK])),
        emit(Op.HASH, node, 16, 4, prefix, domain, zeros(12), stack_items(32)),
        policy_const(domain, bytes([FXMSS_TREE])),
        policy_const(counter, bytes([31])),
        # Parent height is 248 + ordinal. Hash the children in index order.
        # The type byte follows the parent index in an FXMSS address, so generic
        # hashing spells out the complete address at each level.
        static_repeat(8,
            children,
            emit(Op.SLICE, index, index, 0, 7, 1),
            emit(Op.JOIN_BITS, height, counter, ITERATION, 3, 1),
            emit(Op.HASH, node, 16, 7, padded, height, zeros(7), index,
                 domain, zeros(12), child_source)),
        emit(Op.VERIFY_EQUAL, node, sf_root),
    ))


def stateless_program(public_key: bytes, *, witness_message: bool = False) -> bytes:
    """Compile the SHRINCS stateless verifier for the upstream bitcoin-tx context.

    The witness stream is the 5,777-byte signature, beginning with its
    mandatory 0xff indicator. In upstream stage 4 the stream also carries a
    32-byte message before the signature. Otherwise SIGHASH_DEFAULT derives
    the message from this P2MR input.
    """
    if len(public_key) != 48:
        raise ValueError("expected a 48-byte SHRINCS public key")
    seed, stateless_root, stateful_root = public_key[:16], public_key[16:32], public_key[32:]
    header = seed + stateless_root + bytes((0, len(CONTEXT))) + CONTEXT + stateful_root
    r = Reg
    widths = hash_widths(4, 16)
    message = (emit(Op.READ, r.SIGHASH, 32) if witness_message
               else emit(Op.SIGHASH, r.SIGHASH, 0))

    # H_msg_sl selects ten 13-bit FORS indices, a 36-bit tree index and
    # a nine-bit leaf index. The FORS, tree and leaf fields start on byte boundaries.
    challenge = b"".join((
        policy_const(r.HEADER, header),
        emit(Op.SLICE, r.SEED, BYTE_UNITS | r.HEADER, 0, 16, 16),
        emit(Op.SLICE, r.PUBLIC_ROOT, BYTE_UNITS | r.HEADER, 16, 16, 16),
        emit(Op.JOIN, r.PADDED_SEED, 5,
             r.SEED, zeros(15), zeros(15), zeros(15), zeros(3)),
        message,
        emit(Op.READ, r.METADATA, 1),
        emit(Op.VERIFY_EQUAL, r.METADATA, LITERAL, 1, 0xff),
        emit(Op.READ, r.R, 16),
        emit(Op.HASH, r.INNER, 32, 3, r.R, r.HEADER, r.SIGHASH),
        emit(Op.HASH, r.DIGEST, 24, 4, r.R, r.SEED, r.INNER, zeros(4)),
        emit(Op.SLICE, r.TREE, r.DIGEST, 140, 36, 8),
        emit(Op.SLICE, r.KEYPAIR, r.DIGEST, 183, 9, 4),
    ))

    fors = b"".join((
        emit(Op.JOIN, r.PREFIX, 5, r.PADDED_SEED, byte(0), r.TREE, byte(3), r.KEYPAIR),
        static_repeat(10,
            emit(Op.SLICE, r.INDICES, INDEX_BY_ITERATION | r.DIGEST, 0, 13, 2),
            emit(Op.JOIN_BITS, r.INDICES, ITERATION, r.INDICES, 13, 4),
            emit(Op.PATH, STACK_DEST, r.PREFIX, r.INDICES, 0x80 | 13, widths, NEXT_ITEM)),
        emit(Op.HASH, r.NODE, 16, 7,
             r.PADDED_SEED, byte(0), r.TREE, byte(4), r.KEYPAIR, zeros(8), stack_items(10)),
    ))

    # WOTS-TW has 32 nibbles and three checksum nibbles. Each endpoint
    # goes on the result stack until all 35 can be hashed in wire order.
    wots = static_repeat(35,
        emit(Op.SLICE, r.METADATA, BYTE_UNITS | INDEX_BY_ITERATION | r.INDICES, 0, 1, 1),
        emit(Op.READ, r.R, 16),
        emit(Op.CHAIN, STACK_DEST, r.R, r.METADATA, 15, widths, 2, r.PREFIX, ITERATION))
    hypertree = static_repeat(5,
        emit(Op.JOIN, r.PREFIX, 6,
             r.PADDED_SEED, ITERATION, r.TREE, byte(0), r.KEYPAIR, zeros(3)),
        emit(Op.DIGITS, r.INDICES, r.NODE, 0, 4, 32),
        emit(Op.SUM_ABS, r.METADATA, r.INDICES, 15, 2),
        emit(Op.DIGITS, r.METADATA, r.METADATA, 4, 4, 3),
        emit(Op.JOIN, r.INDICES, 2, r.INDICES, r.METADATA),
        wots,
        emit(Op.HASH, r.NODE, 16, 7,
             r.PADDED_SEED, ITERATION, r.TREE, byte(1), r.KEYPAIR, zeros(8), stack_items(35)),
        emit(Op.JOIN, r.PREFIX, 5, r.PADDED_SEED, ITERATION, r.TREE, byte(2), zeros(4)),
        emit(Op.PATH, r.NODE, r.PREFIX, r.KEYPAIR, 9, widths, r.NODE),
        emit(Op.SLICE, r.KEYPAIR, r.TREE, 55, 9, 4),
        emit(Op.SLICE, r.TREE, r.TREE, 0, 55, 8))
    return challenge + fors + hypertree + emit(Op.VERIFY_EQUAL, r.NODE, r.PUBLIC_ROOT)
