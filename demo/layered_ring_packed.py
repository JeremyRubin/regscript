"""Compile the two-layer RING signature for the packed leaf."""

from layered_ring_program import (
    BLOCK_SUM, CHAIN_END, CHALLENGE_DOMAIN, DEPTH, N, PATH_DEPTH, RETRY_THRESHOLD,
    RING_OFFSETS, TWO_LAYER, WIDTH, ring_domain,
)
from register_deque import BankOp, bank_op
from register_encoding import (
    Reduction, branch as conditional, constant, digits as digits_of, hash_segments,
    reduce_bytes, slice_value, verify, verify_equal, zeros,
)
from register_fips205 import ITERATION, byte, emit, static_repeat
from register_policy import PolicyOp, WordFormat, word
from register_vm import Op, STACK_DEST, hash_widths, policy_op, stack_items


def _challenge_header():
    digest, position, temp, limit = 0, 1, 2, 5
    first_index, second_index = 6, 7
    return b"".join((
        slice_value(temp, digest, 0, 32, 4),
        policy_op(PolicyOp.UNPACK, temp, temp, WordFormat.UNSIGNED_LE),
        constant(limit, word(RETRY_THRESHOLD)),
        policy_op(PolicyOp.LT, temp, temp, limit),
        verify(temp),
        slice_value(position, digest, 32, 33, 5),
        slice_value(first_index, digest, 65, 8, 1),
        slice_value(second_index, digest, 73, 6, 1)))


def _decode_challenge():
    digest, temp, branches, top_index = 0, 2, 3, 4
    first_index, second_index, four, fifth, lookup, starts = 6, 7, 8, 11, 12, 13
    # BREAD counts backwards from (4,4), turning both base-five digits
    # into complementary chain starts.
    load_pairs = static_repeat(5, policy_op(PolicyOp.MOVE, lookup, ITERATION),
        static_repeat(5, emit(Op.JOIN_BITS, STACK_DEST, lookup, ITERATION, 8, 2)))
    # Each extracted pair sits above the table, so BREAD skips the pairs
    # already extracted. A field of 25 or greater runs past the stack.
    pairs = static_repeat(18,
        slice_value(first_index, digest, 123, 5, 8, indexed=True),
        policy_op(PolicyOp.BYTEREV, first_index, first_index),
        policy_op(PolicyOp.ADD, first_index, first_index, ITERATION),
        (bank_op(BankOp.READ, 0, first_index, 0xc0 + first_index) + bank_op(BankOp.PUSH, 0, first_index)))
    blocks = static_repeat(9,
        slice_value(four, lookup, 0, 4, 4, byte_units=True, indexed=True),
        # Five depths sum to eight, so their five complementary starts sum to twelve.
        reduce_bytes(Reduction.L1, fifth, four, 0, 8, broadcast=True),
        policy_op(PolicyOp.SUB, fifth, byte(5 * CHAIN_END - BLOCK_SUM), fifth),
        # JOIN_BITS consumes a big-endian field. CHAIN rejects starts above 4.
        policy_op(PolicyOp.BYTEREV, fifth, fifth),
        emit(Op.JOIN_BITS, STACK_DEST, four, fifth, 8, 5))

    return b"".join((
        _challenge_header(),
        # Keep the top index in PATH byte order throughout the walk.
        emit(Op.JOIN_BITS, top_index, second_index, first_index, 8, 8),
        # Only the first 44 of these bits select ring edges.
        slice_value(branches, digest, 79, 48, 6),
        load_pairs, pairs, emit(Op.JOIN, lookup, 1, stack_items(18)), blocks,
        emit(Op.JOIN, starts, 1, stack_items(9)),
        emit(Op.JOIN, temp, 1, stack_items(25))))


def _ring(ring_seed):
    base, modulus, offsets, branches, top_index, index, offset, branch = range(8)
    encoded_index, sibling_index, _, node, opening, starts, digit = range(8, 15)
    widths = hash_widths(1, N)
    # SLICE zero-extends on the left. Reverse the widened field for arithmetic.
    table = b"".join(x.to_bytes(2, "big") for x in RING_OFFSETS)

    chain_prefix = (byte(3), base, ITERATION)
    merge_prefix = (byte(4), base, ITERATION)
    bind_top = verify_equal(index, top_index)

    def finish_sibling(at):
        return emit(Op.CHAIN, opening, opening, digit, CHAIN_END, widths, len(chain_prefix) + 1, *chain_prefix, at)

    def merge(left, right):
        return hash_segments(node, N, *merge_prefix, encoded_index, left, right)

    # Both branches start with the selected child's chain end. At a right
    # child the parent and sibling share the new index. At a left child
    # the parent retains the current index.
    right_child = b"".join((
        policy_op(PolicyOp.LT, branch, index, offset),
        policy_op(PolicyOp.SUB, index, index, offset),
        conditional(branch, policy_op(PolicyOp.ADD, index, index, modulus)),
        policy_op(PolicyOp.PACK, encoded_index, index, WordFormat.SCRIPTNUM),
        finish_sibling(encoded_index), merge(opening, node)))
    left_child = b"".join((
        policy_op(PolicyOp.ADD, sibling_index, index, offset),
        policy_op(PolicyOp.LT, branch, sibling_index, modulus),
        conditional(branch, b"", policy_op(PolicyOp.SUB, sibling_index, sibling_index, modulus)),
        policy_op(PolicyOp.PACK, sibling_index, sibling_index, WordFormat.SCRIPTNUM),
        finish_sibling(sibling_index), merge(node, opening)))
    walk = static_repeat(DEPTH,
        slice_value(branch, branches, 0, 1, 8, indexed=True),
        emit(Op.CHAIN, node, node, byte(0), CHAIN_END, widths, len(chain_prefix) + 1, *chain_prefix, encoded_index),
        emit(Op.READ, opening, N),
        slice_value(digit, starts, 1, 1, 1, byte_units=True, indexed=True),
        slice_value(offset, offsets, 0, 2, 8, byte_units=True, indexed=True),
        policy_op(PolicyOp.BYTEREV, offset, offset),
        conditional(branch, right_child, left_child))

    position = 1  # Reuse this register for the modulus while walking the ring.
    return b"".join((
        bank_op(BankOp.PUSH, 1, position),
        constant(base, ring_domain(ring_seed)),
        emit(Op.JOIN, base, 2, base, position),
        emit(Op.READ, index, 2),
        policy_op(PolicyOp.UNPACK, index, index, WordFormat.UNSIGNED_LE),
        constant(modulus, word(WIDTH)),
        policy_op(PolicyOp.LT, branch, index, modulus),
        verify(branch),
        policy_op(PolicyOp.PACK, encoded_index, index, WordFormat.SCRIPTNUM),
        constant(offsets, table),
        emit(Op.READ, node, N),
        slice_value(digit, starts, 0, 1, 1, byte_units=True),
        emit(Op.CHAIN, node, node, digit, CHAIN_END, widths, 3, byte(1), base, encoded_index),
        hash_segments(node, N, byte(2), base, encoded_index, node),
        walk, policy_op(PolicyOp.BYTEREV, index, index), bind_top,
        emit(Op.JOIN, base, 2, byte(5), base),
        emit(Op.PATH, node, base, top_index, PATH_DEPTH, hash_widths(2, N), node),
        bank_op(BankOp.POP, 1, position)))


def _hypertree(upper_seed, root):
    tree = TWO_LAYER
    seed, position, leaf, context, address, counter, digits, temp, start, opening = range(10)
    node = 11
    end = (1 << tree.digit_bits) - 1
    chains = static_repeat(tree.lanes,
        slice_value(start, digits, 0, 1, 1, byte_units=True, indexed=True),
        emit(Op.READ, opening, N),
        emit(Op.CHAIN, STACK_DEST, opening, start, end, hash_widths(1, N), 2, address, ITERATION))

    def path(height):
        return emit(Op.PATH, node, context, leaf, height, hash_widths(tree.coordinate_bytes, N), node)

    is_top = policy_op(PolicyOp.NUMEQUAL, temp, ITERATION, byte(tree.layers - 1))
    merkle_path = is_top + conditional(temp, path(tree.top_height), path(tree.height))
    address_context = emit(Op.JOIN, context, 5, byte(14), seed, ITERATION, zeros(3), position)
    layers = static_repeat(tree.layers,
        slice_value(leaf, position, 40 - tree.height, tree.height, tree.coordinate_bytes),
        slice_value(position, position, 0, 40 - tree.height, 5),
        address_context,
        emit(Op.JOIN, address, 3, byte(4), context, leaf),
        emit(Op.READ, counter, 4),
        hash_segments(digits, N, byte(3), address, node, counter),
        digits_of(digits, digits, 0, tree.digit_bits, tree.lanes),
        reduce_bytes(Reduction.L1, temp, digits, 0, 2, broadcast=True),
        verify_equal(temp, tree.target.to_bytes(2, "little")),
        chains,
        hash_segments(node, N, byte(5), address, stack_items(tree.lanes)),
        merkle_path)
    return constant(seed, upper_seed) + layers + verify_equal(node, root)


def program(ring_seed, upper_seed, root):
    """Compile the RING instruction body."""
    if any(len(value) != N for value in (ring_seed, upper_seed, root)):
        raise ValueError("the ring seed, upper seed and root must each be 16 bytes")
    digest, prefix, randomizer, counter, message = range(5)
    return b"".join((
        constant(prefix, CHALLENGE_DOMAIN + ring_seed),
        emit(Op.READ, randomizer, N), emit(Op.READ, counter, 4),
        emit(Op.SIGHASH, message, 0),
        hash_segments(digest, 32, prefix, randomizer, counter, message),
        _decode_challenge(), _ring(ring_seed), _hypertree(upper_seed, root)))
