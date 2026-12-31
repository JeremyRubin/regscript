"""Compile the RING signature template and the earlier study programs."""

from hashlib import sha256

from register_deque import BankOp, bank_op
from register_fips205 import BYTE_UNITS, INDEX_BY_ITERATION, ITERATION, LITERAL, byte, emit, static_repeat, zeros
from register_policy import PolicyOp, WordFormat, scalar_word
from register_vm import Op, STACK_DEST, hash_widths, policy_const, policy_if, policy_op, stack_items
from yukon_wct import Hypertree


WIDTH = 16_381
DEPTH = 44
CHAIN_END = 4
BLOCK_SUM = 8
PATH_DEPTH = 14
N = 16
RETRY_THRESHOLD = 213_526_732
CHALLENGE_DOMAIN = b"LR8/challenge/v1"
REFERENCE = Hypertree(layers=3, height=11, lanes=22, digit_bits=6, target=985, coordinate_bytes=3)
RADIX16 = Hypertree(layers=3, height=11, lanes=32, digit_bits=4, target=336, coordinate_bytes=3)
TWO_LAYER = Hypertree(layers=2, height=17, top_height=16, lanes=32, digit_bits=4, target=320,
                      coordinate_bytes=3)

# Signing descends layers 0..43 using 2^(-layer) mod WIDTH. The verifier
# climbs the same path in reverse. These offsets depend only on the geometry.
RING_OFFSETS = tuple(pow(2, -layer, WIDTH) for layer in reversed(range(DEPTH)))


def ring_domain(seed):
    return sha256(b"Bitcoin/P2MR/LayeredRing/bottom/v1\x00" + seed).digest()[:N]


def _challenge_header():
    digest, position, temp, limit = 0, 1, 2, 5
    first_index, second_index = 6, 7
    return b"".join((
        emit(Op.SLICE, temp, digest, 0, 32, 4),
        policy_op(PolicyOp.UNPACK, temp, temp, WordFormat.UNSIGNED_LE),
        policy_const(limit, scalar_word(RETRY_THRESHOLD)),
        policy_op(PolicyOp.LT, temp, temp, limit),
        policy_op(PolicyOp.VERIFY, 0, temp),
        emit(Op.SLICE, position, digest, 32, 33, 5),
        emit(Op.SLICE, first_index, digest, 65, 8, 1),
        emit(Op.SLICE, second_index, digest, 73, 6, 1)))


def _decode_challenge(declared):
    digest, temp, branches, top_index = 0, 2, 3, 4
    first_index, second_index, four, fifth, lookup, starts = 6, 7, 8, 11, 12, 13
    # PEEK counts backwards from (4,4), turning both base-five digits
    # into complementary chain starts.
    load_pairs = static_repeat(5, policy_op(PolicyOp.MOVE, lookup, ITERATION),
        static_repeat(5, emit(Op.JOIN_BITS, STACK_DEST, lookup, ITERATION, 8, 2)))
    # Each extracted pair sits above the table, so PEEK skips the pairs
    # already extracted. A field of 25 or greater runs past the stack.
    pairs = static_repeat(18,
        emit(Op.SLICE, first_index, INDEX_BY_ITERATION | digest, 123, 5, 8),
        policy_op(PolicyOp.ADD, first_index, first_index, ITERATION),
        (bank_op(BankOp.READ, 0, first_index, 0xc0 + first_index) + bank_op(BankOp.PUSH, 0, first_index)
         if declared else policy_op(PolicyOp.PEEK, STACK_DEST, first_index)))
    blocks = static_repeat(9,
        emit(Op.SLICE, four, BYTE_UNITS | INDEX_BY_ITERATION | lookup, 0, 4, 4),
        # Five depths sum to eight, so their five complementary starts sum to twelve.
        emit(Op.SUM_ABS, fifth, four, 0, 8),
        policy_op(PolicyOp.SUB, fifth, byte(5 * CHAIN_END - BLOCK_SUM), fifth),
        # CHAIN rejects a fifth start outside 0..4 when consuming it.
        emit(Op.JOIN_BITS, STACK_DEST, four, fifth, 8, 5))

    return b"".join((
        _challenge_header(),
        # The ring comparison and PATH consume the same big-endian word.
        emit(Op.JOIN_BITS, top_index, second_index, first_index, 8, 8),
        # Only the first 44 of these bits select ring edges.
        emit(Op.SLICE, branches, digest, 79, 48, 6),
        load_pairs, pairs, emit(Op.JOIN, lookup, 1, stack_items(18)), blocks,
        emit(Op.JOIN, starts, 1, stack_items(9)),
        emit(Op.JOIN, temp, 1, stack_items(25))))


def _study_decode_challenge():
    digest, temp, branches, top_index, limit = 0, 2, 3, 4, 5
    first_index, second_index, first_pair, second_pair, four, fifth, lookup, starts = range(6, 14)
    # PEEK counts from the top. Each lookup returns the first two chain
    # starting positions for one of the 25 admissible base-five digit pairs.
    pairs = b"".join(bytes((CHAIN_END - a, CHAIN_END - b))
                     for a in reversed(range(5)) for b in reversed(range(5)))
    load_pairs = static_repeat(25,
        emit(Op.SLICE, STACK_DEST, BYTE_UNITS | INDEX_BY_ITERATION | lookup, 0, 2, 2))

    # Each completed block sits above the pairs, so the next PEEK skips
    # one stack item per previous iteration. A field >= 25 fails PEEK.
    blocks = static_repeat(9,
        emit(Op.SLICE, temp, INDEX_BY_ITERATION | digest, 123, 10, 2),
        emit(Op.SLICE, first_index, temp, 6, 5, 8),
        emit(Op.SLICE, second_index, temp, 11, 5, 8),
        policy_op(PolicyOp.ADD, first_index, first_index, ITERATION),
        policy_op(PolicyOp.ADD, second_index, second_index, ITERATION),
        policy_op(PolicyOp.PEEK, first_pair, first_index),
        policy_op(PolicyOp.PEEK, second_pair, second_index),
        emit(Op.JOIN, four, 2, first_pair, second_pair),
        # Five depths sum to eight, so their five complementary starts sum to twelve.
        emit(Op.SUM_ABS, fifth, four, 0, 8),
        policy_op(PolicyOp.SUB, fifth, byte(5 * CHAIN_END - BLOCK_SUM), fifth),
        policy_op(PolicyOp.LT, temp, fifth, byte(5)),
        policy_op(PolicyOp.VERIFY, 0, temp),
        emit(Op.JOIN_BITS, fifth, zeros(0), fifth, 3, 1),
        emit(Op.JOIN, STACK_DEST, 2, four, fifth))

    return b"".join((
        _challenge_header(),
        emit(Op.JOIN_BITS, top_index, second_index, first_index, 8, 8),
        policy_const(limit, scalar_word(WIDTH)),
        policy_op(PolicyOp.LT, temp, top_index, limit),
        policy_op(PolicyOp.VERIFY, 0, temp),
        emit(Op.SLICE, branches, digest, 79, DEPTH, 6),
        emit(Op.JOIN_BITS, branches, branches, byte(0), 4, 6),
        policy_const(lookup, pairs), load_pairs, blocks,
        emit(Op.JOIN, starts, 1, stack_items(9)),
        emit(Op.JOIN, temp, 1, stack_items(25))))


def _ring(ring_seed, study, declared):
    base, modulus, offsets, branches, top_index, index, offset, branch = range(8)
    encoded_index, sibling_index, parent_prefix, node, opening, starts, digit = range(8, 15)
    widths = hash_widths(1, N)
    # SLICE zero-extends each table entry directly into an arithmetic word.
    table = b"".join(x.to_bytes(2, "big") for x in RING_OFFSETS)

    chain_prefix = (byte(3), base, ITERATION)
    merge_prefix = (byte(4), base, ITERATION)
    prefix_setup = b""
    bind_top = emit(Op.VERIFY_EQUAL, index, top_index)
    if study:
        chain_prefix = (base, ITERATION)
        merge_prefix = (parent_prefix, ITERATION)
        prefix_setup = emit(Op.JOIN, parent_prefix, 2, byte(4), base) + emit(Op.JOIN, base, 2, byte(3), base)
        bind_top += emit(Op.SLICE, base, BYTE_UNITS | base, 1, 21, 21)

    def finish_sibling(at):
        return emit(Op.CHAIN, opening, opening, digit, CHAIN_END, widths, len(chain_prefix) + 1, *chain_prefix, at)

    def merge(left, right):
        return emit(Op.HASH, node, N, len(merge_prefix) + 3, *merge_prefix, encoded_index, left, right)

    # Both branches start with the selected child's chain end. At a right
    # child the parent and sibling share the new index. At a left child
    # the parent retains the current index.
    right_child = b"".join((
        policy_op(PolicyOp.SUB, index, index, offset),
        policy_op(PolicyOp.LT, branch, index, byte(0)),
        policy_if(branch, policy_op(PolicyOp.ADD, index, index, modulus)),
        policy_op(PolicyOp.PACK, encoded_index, index, WordFormat.SCRIPTNUM),
        finish_sibling(encoded_index), merge(opening, node)))
    left_child = b"".join((
        policy_op(PolicyOp.ADD, sibling_index, index, offset),
        policy_op(PolicyOp.LT, branch, sibling_index, modulus),
        policy_if(branch, b"", policy_op(PolicyOp.SUB, sibling_index, sibling_index, modulus)),
        policy_op(PolicyOp.PACK, sibling_index, sibling_index, WordFormat.SCRIPTNUM),
        finish_sibling(sibling_index), merge(node, opening)))
    walk = static_repeat(DEPTH,
        emit(Op.SLICE, branch, INDEX_BY_ITERATION | branches, 0, 1, 1),
        policy_op(PolicyOp.NOT, branch, branch),
        emit(Op.CHAIN, node, node, byte(0), CHAIN_END, widths, len(chain_prefix) + 1, *chain_prefix, encoded_index),
        emit(Op.READ, opening, N),
        emit(Op.SLICE, digit, BYTE_UNITS | INDEX_BY_ITERATION | starts, 1, 1, 1),
        emit(Op.SLICE, offset, BYTE_UNITS | INDEX_BY_ITERATION | offsets, 0, 2, 8),
        policy_if(branch, left_child, right_child))

    position = 1  # Reuse this register for the modulus while walking the ring.
    return b"".join((
        bank_op(BankOp.PUSH, 1, position) if declared else policy_op(PolicyOp.TOALT, 0, position),
        policy_const(base, ring_domain(ring_seed)),
        emit(Op.JOIN, base, 2, base, position),
        emit(Op.READ, index, 2),
        policy_op(PolicyOp.UNPACK, index, index, WordFormat.UNSIGNED_LE),
        policy_const(modulus, scalar_word(WIDTH)),
        policy_op(PolicyOp.LT, branch, index, modulus),
        policy_op(PolicyOp.VERIFY, 0, branch),
        policy_op(PolicyOp.PACK, encoded_index, index, WordFormat.SCRIPTNUM),
        policy_const(offsets, table),
        emit(Op.READ, node, N),
        emit(Op.SLICE, digit, BYTE_UNITS | starts, 0, 1, 1),
        emit(Op.CHAIN, node, node, digit, CHAIN_END, widths, 3, byte(1), base, encoded_index),
        emit(Op.HASH, node, N, 4, byte(2), base, encoded_index, node),
        prefix_setup, walk, bind_top,
        emit(Op.JOIN, base, 2, byte(5), base),
        emit(Op.PATH, node, base, top_index, PATH_DEPTH, hash_widths(2, N), node),
        bank_op(BankOp.POP, 1, position) if declared else policy_op(PolicyOp.FROMALT, position)))


def _hypertree(upper_seed, root, tree, study):
    seed, position, leaf, context, address, counter, digits, temp, start, opening = range(10)
    node = 11
    end = (1 << tree.digit_bits) - 1
    chains = static_repeat(tree.lanes,
        emit(Op.SLICE, start, BYTE_UNITS | INDEX_BY_ITERATION | digits, 0, 1, 1),
        emit(Op.READ, opening, N),
        emit(Op.CHAIN, STACK_DEST, opening, start, end, hash_widths(1, N), 2, address, ITERATION))

    def path(height):
        return emit(Op.PATH, node, context, leaf, height, hash_widths(tree.coordinate_bytes, N), node)

    merkle_path = path(tree.height)
    if tree.top_height is not None:
        # Only the remaining high position bits select a leaf in the top tree.
        is_top = policy_op(PolicyOp.NUMEQUAL, temp, ITERATION, byte(tree.layers - 1))
        merkle_path = is_top + policy_if(temp, path(tree.top_height), merkle_path)
    # The legacy radix-64 encoding pads the last digit with four zero bits.
    pad = emit(Op.JOIN, digits, 2, digits, byte(0)) if tree.lanes * tree.digit_bits > 8 * N else b""
    address_context = emit(Op.JOIN, context, 5, byte(14), seed, ITERATION, zeros(3), position)
    if study:
        address_context = (emit(Op.JOIN, temp, 2, zeros(3), position)
                           + emit(Op.JOIN, context, 4, byte(14), seed, ITERATION, temp))
    layers = static_repeat(tree.layers,
        emit(Op.SLICE, leaf, position, 40 - tree.height, tree.height, tree.coordinate_bytes),
        emit(Op.SLICE, position, position, 0, 40 - tree.height, 5),
        address_context,
        emit(Op.JOIN, address, 3, byte(4), context, leaf),
        emit(Op.READ, counter, 4),
        emit(Op.HASH, digits, N, 4, byte(3), address, node, counter),
        pad, emit(Op.DIGITS, digits, digits, 0, tree.digit_bits, tree.lanes),
        emit(Op.SUM_ABS, temp, digits, 0, 2),
        emit(Op.VERIFY_EQUAL, temp, LITERAL, 2) + tree.target.to_bytes(2, "big"),
        chains,
        emit(Op.HASH, node, N, 3, byte(5), address, stack_items(tree.lanes)),
        merkle_path)
    return policy_const(seed, upper_seed) + layers + emit(Op.VERIFY_EQUAL, node, LITERAL, N) + root


def program(ring_seed, upper_seed, root, study_tree=None, *, declared=False):
    """Compile the BIP template or one of the study templates."""
    if any(len(value) != N for value in (ring_seed, upper_seed, root)):
        raise ValueError("the ring seed, upper seed and root must each be 16 bytes")
    study = study_tree is not None
    tree = study_tree if study else TWO_LAYER
    decoder = _study_decode_challenge() if study else _decode_challenge(declared)
    digest, prefix, randomizer, counter, message = range(5)
    return b"".join((
        policy_const(prefix, CHALLENGE_DOMAIN + ring_seed),
        emit(Op.READ, randomizer, N), emit(Op.READ, counter, 4),
        emit(Op.SIGHASH, message, 0),
        emit(Op.HASH, digest, 32, 4, prefix, randomizer, counter, message),
        decoder, _ring(ring_seed, study, declared), _hypertree(upper_seed, root, tree, study)))
