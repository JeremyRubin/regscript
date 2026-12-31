"""Compile the two Yukon signing profiles for the packed leaf."""

from register_deque import BankOp, bank_op
from register_encoding import (
    Reduction, branch, constant, digits as digits_of, hash_segments, reduce_bytes, slice_value, verify_equal,
)
from register_fips205 import ITERATION, NEXT_ITEM, byte, emit, static_repeat
from register_policy import PolicyOp
from register_vm import STACK_DEST, Op, hash_widths, policy_op, stack_items
from yukon_portable import (
    CHAINS, COUNTER_BYTES, DIGIT_BITS, END, FORS_HEIGHT, FORS_TREES, HEIGHT, LAYERS, N, TARGET,
)
from yukon_register import ROWS, ROW_HEIGHT, TOP_HEIGHT


def graph_program():
    seed, digest, position, packet, address, child = 0, 3, 4, 5, 6, 7
    index, digits, digit, sibling, even, parent, other = range(8, 15)
    width = hash_widths(1, N)
    # Save the public graph walk in forward order. Open its nodes in reverse.
    addresses = static_repeat(ROWS,
        slice_value(index, digest, 176, 4, 1, indexed=True),
        slice_value(digits, digest, 0, 1, 1, byte_units=True, indexed=True),
        emit(Op.JOIN, packet, 4, ITERATION, parent, index, digits),
        bank_op(BankOp.PUSH, 1, packet),
        slice_value(parent, parent, 4, 4, 1),
        emit(Op.JOIN_BITS, parent, parent, index, 4, 1))

    def merge(left, right):
        return hash_segments(child, N, byte(14), address, ITERATION, parent, left, right)

    edges = static_repeat(ROW_HEIGHT,
        slice_value(digit, digits, 0, 1, 1, byte_units=True, indexed=True),
        slice_value(even, index, 7, 1, 1),
        policy_op(PolicyOp.NOT, even, even),
        slice_value(parent, index, 0, 7, 1),
        policy_op(PolicyOp.XOR, other, index, byte(1)),
        emit(Op.CHAIN, child, child, byte(0), 3, width, 4, byte(13), address, ITERATION, index),
        emit(Op.READ, sibling, N),
        emit(Op.CHAIN, sibling, sibling, digit, 3, width, 4, byte(13), address, ITERATION, other),
        branch(even, merge(child, sibling), merge(sibling, child)),
        policy_op(PolicyOp.MOVE, index, parent))

    rows = static_repeat(ROWS,
        bank_op(BankOp.POP, 1, packet),
        slice_value(address, packet, 0, 2, 2, byte_units=True),
        emit(Op.JOIN, address, 3, seed, position, address),
        slice_value(index, packet, 2, 1, 1, byte_units=True),
        digits_of(digits, packet, 24, 2, 4),
        reduce_bytes(Reduction.L1, digit, digits, 3, 1, broadcast=True),
        emit(Op.READ, sibling, N),
        emit(Op.CHAIN, sibling, sibling, digit, 12, width, 3, byte(11), address, index),
        hash_segments(child, N, byte(12), address, index, sibling, child),
        edges)
    return b"".join((
        slice_value(parent, digest, 224, 5, 1), addresses, constant(child, bytes(N)), rows,
        slice_value(index, digest, 224, 5, 1),
        emit(Op.JOIN, address, 3, byte(15), seed, position),
        emit(Op.PATH, child, address, index, TOP_HEIGHT, width, child)))


def fors_program():
    """Consume the FORS openings and write root r7 using seed r0, digest r3 and position r4."""
    seed, digest, pos, prefix, index, child = 0, 3, 4, 5, 6, 7
    loop = static_repeat(FORS_TREES,
        slice_value(index, digest, 0, FORS_HEIGHT, 2, indexed=True),
        emit(Op.JOIN_BITS, index, ITERATION, index, FORS_HEIGHT, 3),
        emit(Op.PATH, STACK_DEST, prefix, index, 128 + FORS_HEIGHT, hash_widths(3, N), NEXT_ITEM))
    return b"".join((emit(Op.JOIN, prefix, 3, byte(1), seed, pos), loop,
                     hash_segments(child, N, byte(2), seed, pos, stack_items(FORS_TREES))))


def hypertree_program(commitment):
    """Authenticate the child root r7 at the position r4 under seed r0."""
    if len(commitment) != 32:
        raise ValueError("expected a 32-byte public key commitment")
    seed, pos, prefix, child, leaf, address, challenge, state, value = 0, 4, 5, 7, 8, 9, 10, 11, 12
    chains = static_repeat(CHAINS,
        slice_value(value, challenge, 0, 1, 1, byte_units=True, indexed=True),
        emit(Op.READ, state, N),
        emit(Op.CHAIN, STACK_DEST, state, value, END, hash_widths(1, N), 3, byte(4), address, ITERATION))
    layers = static_repeat(LAYERS,
        slice_value(leaf, pos, 64 - HEIGHT, HEIGHT, 2),
        slice_value(pos, pos, 0, 64 - HEIGHT, 8),
        emit(Op.JOIN, prefix, 3, seed, ITERATION, pos),
        emit(Op.JOIN, address, 2, prefix, leaf),
        emit(Op.READ, value, COUNTER_BYTES),
        hash_segments(challenge, 17, byte(3), address, child, value),
        digits_of(challenge, challenge, 0, DIGIT_BITS, CHAINS),
        reduce_bytes(Reduction.L1, value, challenge, 0, 2, broadcast=True),
        verify_equal(value, TARGET.to_bytes(2, "little")),
        chains,
        hash_segments(child, N, byte(5), address, stack_items(CHAINS)),
        emit(Op.JOIN, prefix, 2, byte(6), prefix),
        emit(Op.PATH, child, prefix, leaf, HEIGHT, hash_widths(2, N), child))
    return b"".join((layers,
        hash_segments(child, 32, byte(7), seed, child),
        verify_equal(child, commitment)))


def program(commitment, *, graph):
    seed, salt, message, digest, pos = range(5)
    return b"".join((
        emit(Op.READ, seed, N),
        emit(Op.READ, salt, N),
        emit(Op.SIGHASH, message, 0),
        hash_segments(digest, 32, byte(0), seed, salt, message),
        slice_value(pos, digest, 17, 5, 8, byte_units=True),
        graph_program() if graph else fors_program(), hypertree_program(commitment),
    ))
