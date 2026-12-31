"""Construct the SHA2-128s Pure verifier in the experimental register leaf."""

from enum import IntEnum
from hashlib import sha256

from compact_fips205 import key_fields
from register_deque import bank_source, deque_program
from register_encoding import (
    CHAIN_WITNESS, Reduction, branch, chain_byte, constant, digits, hash_segments,
    join_segments, reduce_bytes, slice_value, specstr, verify_equal, zeros as packed_zeros,
)
from register_policy import PolicyOp
from register_vm import LEAF_VERSION, STACK_DEST, Op, hash_widths, indexed_byte, policy_op, stack_items

ITERATION = 48
BYTE_UNITS = 128
INDEX_BY_ITERATION = 64
NEXT_ITEM = 255
LITERAL = 255


class Reg(IntEnum):
    METADATA = 0
    INNER = 1
    PADDED_SEED = 2
    HEADER = 3
    SEED = 4
    PUBLIC_ROOT = 5
    R = 6
    SIGHASH = 7
    DIGEST = 8
    TREE = 9
    KEYPAIR = 10
    PREFIX = 11
    INDICES = 12
    NODE = 13
    ROOTS = 14
    CHECKSUM = 15


def byte(value):
    return 16 + value


def zeros(length):
    return 32 + length


def emit(op, dest, *operands):
    return bytes((16 * op + dest, *operands))


def static_repeat(count, *instructions):
    body = b"".join(instructions)
    return emit(Op.REPEAT, 0, count - 1, len(body)) + body


def _scalar_wots():
    """Read and advance one signature chain per iteration, then collect endpoints."""
    r = Reg
    return static_repeat(35,
        emit(Op.SLICE, r.CHECKSUM, BYTE_UNITS | INDEX_BY_ITERATION | r.INDICES, 0, 1, 1),
        emit(Op.READ, r.R, 16),
        emit(Op.CHAIN, r.R, r.R, r.CHECKSUM, 15, 4, 16, 3, r.PREFIX, zeros(3), ITERATION),
        emit(Op.COLLECT, r.ROOTS, r.R))


def program(public_key, *, wots_op=Op.CHAINS):
    """Return all transmitted bytecode, including the 32-byte key commitment."""
    r = Reg
    if wots_op == Op.CHAIN:
        wots = _scalar_wots()
    elif wots_op in (Op.MAP, Op.CHAINS):
        kernel = (Op.CHAIN,) if wots_op == Op.MAP else ()
        wots = emit(wots_op, r.ROOTS, *kernel, r.PREFIX, r.INDICES, 15, 4, 16)
    else:
        raise ValueError("unsupported WOTS chain computation")
    return _program(public_key, wots, stack_results=False)


def _stack_wots(indexed_digits, chain_prefix):
    r = Reg
    start = indexed_byte(r.INDICES) if indexed_digits else r.METADATA
    load_digit = b"" if indexed_digits else emit(
        Op.SLICE, start, BYTE_UNITS | INDEX_BY_ITERATION | r.INDICES, 0, 1, 1,
    )
    return static_repeat(35,
        load_digit,
        emit(Op.READ, r.R, 16),
        emit(Op.CHAIN, STACK_DEST, r.R, start, 15, hash_widths(4, 16),
             len(chain_prefix), *chain_prefix))


def stack_program(public_key, *, indexed_digits=False):
    """Use the original flat-leaf body for its committed study vectors."""
    wots = _stack_wots(indexed_digits, (Reg.PREFIX, ITERATION))
    return _program(public_key, wots, stack_results=True)


def _metadata(public_key, stack_results):
    r = Reg
    commitment = sha256(b"".join(key_fields(public_key))).digest()
    verify = emit(Op.VERIFY_EQUAL, r.INNER, LITERAL, len(commitment)) + commitment
    if stack_results:
        # Read the same commitment preimage in two pieces. The MGF seed
        # and public root still come from their original byte offsets.
        return b"".join((
            emit(Op.READ, r.PADDED_SEED, 64),
            emit(Op.READ, r.HEADER, 64),
            emit(Op.HASH, r.INNER, 32, 2, r.PADDED_SEED, r.HEADER),
            verify,
            emit(Op.SLICE, r.SEED, BYTE_UNITS | r.PADDED_SEED, 0, 16, 16),
            emit(Op.SLICE, r.PUBLIC_ROOT, BYTE_UNITS | r.HEADER, 16, 16, 16),
        ))
    return b"".join((
        emit(Op.READ, r.METADATA, 128),
        emit(Op.HASH, r.INNER, 32, 1, r.METADATA),
        verify,
        emit(Op.SLICE, r.PADDED_SEED, BYTE_UNITS | r.METADATA, 0, 64, 64),
        emit(Op.SLICE, r.HEADER, BYTE_UNITS | r.METADATA, 64, 64, 64),
        emit(Op.SLICE, r.SEED, BYTE_UNITS | r.METADATA, 0, 16, 16),
        emit(Op.SLICE, r.PUBLIC_ROOT, BYTE_UNITS | r.METADATA, 80, 16, 16),
    ))


def _program(public_key, wots, *, stack_results):
    r = Reg
    if stack_results:
        # Stack-producing loops leave roots in ascending FIPS order.
        fors_dest, append_fors = STACK_DEST, b""
        fors_roots, wots_roots = stack_items(14), stack_items(35)
        checksum = r.METADATA
        widths = (hash_widths(4, 16),)
        lane_padding = (zeros(3),)
    else:
        fors_dest = r.NODE
        append_fors = emit(Op.JOIN, r.ROOTS, 2, r.ROOTS, r.NODE)
        fors_roots = wots_roots = r.ROOTS
        checksum = r.CHECKSUM
        widths = (4, 16)
        lane_padding = ()
    address = (r.PADDED_SEED, ITERATION, r.TREE)
    prefix = emit(Op.JOIN, r.PREFIX, 5 + len(lane_padding),
                  *address, byte(0), r.KEYPAIR, *lane_padding)
    header = (r.HEADER,)
    return b"".join((
        _metadata(public_key, stack_results),
        emit(Op.READ, r.R, 16),
        emit(Op.SIGHASH, r.SIGHASH, 0),
        emit(Op.HASH, r.INNER, 32, 2 + len(header), r.R, *header, r.SIGHASH),
        emit(Op.HASH, r.DIGEST, 30, 4, r.R, r.SEED, r.INNER, zeros(4)),
        emit(Op.SLICE, r.TREE, r.DIGEST, 170, 54, 8),
        emit(Op.SLICE, r.KEYPAIR, r.DIGEST, 231, 9, 4),
        emit(Op.JOIN, r.PREFIX, 5, r.PADDED_SEED, byte(0), r.TREE, byte(3), r.KEYPAIR),
        static_repeat(14,
            emit(Op.SLICE, r.INDICES, INDEX_BY_ITERATION | r.DIGEST, 0, 12, 2),
            emit(Op.JOIN_BITS, r.INDICES, ITERATION, r.INDICES, 12, 4),
            emit(Op.PATH, fors_dest, r.PREFIX, r.INDICES, 128 + 12, *widths, NEXT_ITEM),
            append_fors),
        emit(Op.HASH, r.NODE, 16, 7,
             r.PADDED_SEED, byte(0), r.TREE, byte(4), r.KEYPAIR, zeros(8), fors_roots),
        static_repeat(7,
            prefix,
            # Thirty-two message nibbles and three nibbles of their checksum.
            emit(Op.DIGITS, r.INDICES, r.NODE, 0, 4, 32),
            emit(Op.SUM_ABS, checksum, r.INDICES, 15, 2),
            emit(Op.DIGITS, checksum, checksum, 4, 4, 3),
            emit(Op.JOIN, r.INDICES, 2, r.INDICES, checksum),
            wots,
            emit(Op.HASH, r.NODE, 16, len(address) + 4,
                 *address, byte(1), r.KEYPAIR, zeros(8), wots_roots),
            emit(Op.JOIN, r.PREFIX, len(address) + 2, *address, byte(2), zeros(4)),
            emit(Op.PATH, r.NODE, r.PREFIX, r.KEYPAIR, 9, *widths, r.NODE),
            emit(Op.SLICE, r.KEYPAIR, r.TREE, 55, 9, 4),
            emit(Op.SLICE, r.TREE, r.TREE, 0, 55, 8)),
        emit(Op.VERIFY_EQUAL, r.NODE, r.PUBLIC_ROOT),
    ))


def initial_stack(signature, public_key):
    if len(signature) != 7856:
        raise ValueError("expected a 7,856-byte SHA2-128s signature")
    fields = b"".join(key_fields(public_key))
    return (fields, *(signature[i:i + 16] for i in range(0, len(signature), 16)))


def deque_verifier(public_key, *, prefix=b""):
    """Compile the Pure SHA2-128s leaf. The stream is the FIPS signature alone."""
    if len(public_key) != 32:
        raise ValueError("expected a 32-byte public key")
    r = Reg
    widths = hash_widths(4, 16)
    # Each group empties m0 before the next one. The largest group is
    # 35 chain endpoints of 16 bytes each, regardless of the signature.
    challenge = b"".join((
        constant(r.SEED, public_key[:16]),
        constant(r.PUBLIC_ROOT, public_key[16:]),
        emit(Op.READ, r.R, 16),
        specstr(STACK_DEST, 6),  # Pure mode, context length and Bitcoin context
        emit(Op.SIGHASH, STACK_DEST, 0),
        hash_segments(r.INNER, 32, r.R, r.SEED, r.PUBLIC_ROOT, stack_items(2)),
        hash_segments(r.DIGEST, 30, r.R, r.SEED, r.INNER, packed_zeros(4)),
        slice_value(r.TREE, r.DIGEST, 170, 54, 8),
        slice_value(r.KEYPAIR, r.DIGEST, 231, 9, 4),
    ))
    # FORS shares the bottom layer's padded seed, layer byte and tree index.
    fors = b"".join((
        join_segments(r.PREFIX, r.ROOTS, byte(3), r.KEYPAIR),
        static_repeat(14,
            slice_value(r.INDICES, r.DIGEST, 0, 12, indexed=True),
            emit(Op.JOIN_BITS, r.INDICES, ITERATION, r.INDICES, 12, 4),
            emit(Op.PATH, STACK_DEST, r.PREFIX, r.INDICES, 128 + 12, widths, NEXT_ITEM)),
        hash_segments(r.NODE, 16, r.ROOTS, byte(4), r.KEYPAIR, packed_zeros(8), stack_items(14)),
    ))
    checksum = r.METADATA
    wots = b"".join((
        digits(STACK_DEST, r.NODE, 0, 4, 32),
        reduce_bytes(Reduction.L1, checksum, bank_source(0, 0), 15, 2, broadcast=True),
        # Convert the little-endian sum to FIPS most-significant-first nibbles.
        policy_op(PolicyOp.BYTEREV, checksum, checksum),
        digits(STACK_DEST, checksum, 4, 4, 3),
        join_segments(r.INDICES, stack_items(2)),
        static_repeat(35,
            emit(Op.CHAIN, STACK_DEST, CHAIN_WITNESS, chain_byte(r.INDICES), 15, widths,
                 5, r.ROOTS, byte(0), r.KEYPAIR, packed_zeros(3), ITERATION)),
        hash_segments(r.NODE, 16, r.ROOTS, byte(1), r.KEYPAIR, packed_zeros(8), stack_items(35)),
    ))
    layers = static_repeat(7,
        join_segments(r.ROOTS, r.SEED, packed_zeros(48), ITERATION, r.TREE),
        branch(ITERATION, b"", fors),
        wots,
        join_segments(r.PREFIX, r.ROOTS, byte(2), packed_zeros(4)),
        emit(Op.PATH, r.NODE, r.PREFIX, r.KEYPAIR, 9, widths, r.NODE),
        slice_value(r.KEYPAIR, r.TREE, 55, 9, 4),
        slice_value(r.TREE, r.TREE, 0, 55, 8))
    return deque_program([], prefix + challenge + layers + verify_equal(r.NODE, r.PUBLIC_ROOT))


def declared_verifier(public_key, *, opening, directory_root=None):
    """Build the fixed-slot opening comparisons or certified-directory study."""
    r = Reg
    padded, header = key_fields(public_key)
    if opening == "witness":
        metadata = b"".join((
            emit(Op.READ, r.PADDED_SEED, 64),
            emit(Op.READ, r.SEED, 16),
            emit(Op.READ, r.PUBLIC_ROOT, 16),
            emit(Op.READ, r.HEADER, 32),
            hash_segments(r.INNER, 32, r.PADDED_SEED, r.SEED, r.PUBLIC_ROOT, r.HEADER),
            verify_equal(r.INNER, sha256(padded + header).digest()),
        ))
    elif opening in ("embedded", "reconstructed"):
        load_pad = (constant(r.PADDED_SEED, padded) if opening == "embedded" else
                    emit(Op.JOIN, r.PADDED_SEED, 2, r.SEED, packed_zeros(48)))
        metadata = b"".join((constant(r.SEED, header[:16]), load_pad,
                             constant(r.PUBLIC_ROOT, header[16:32]),
                             constant(r.HEADER, header[32:])))
    else:
        raise ValueError("unknown SLH opening")

    layers = 7
    check = verify_equal(r.NODE, r.PUBLIC_ROOT)
    if directory_root is not None:
        if len(directory_root) != 32:
            raise ValueError("wrong directory root length")
        # The directory authenticates the child of the omitted top layer.
        layers -= 1
        check = b"".join((
            hash_segments(r.NODE, 32, byte(0), r.KEYPAIR, r.NODE),
            emit(Op.PATH, r.NODE, byte(1), r.KEYPAIR, 9, hash_widths(4, 32), r.NODE),
            verify_equal(r.NODE, directory_root),
        ))

    widths = hash_widths(4, 16)
    checksum = r.METADATA
    wots = static_repeat(35,
        slice_value(checksum, r.INDICES, 0, 1, byte_units=True, indexed=True),
        emit(Op.READ, r.R, 16),
        emit(Op.CHAIN, STACK_DEST, r.R, checksum, 15, widths, 5,
             r.ROOTS, byte(0), r.KEYPAIR, packed_zeros(3), ITERATION))
    body = b"".join((
        metadata, emit(Op.READ, r.R, 16), emit(Op.SIGHASH, r.SIGHASH, 0),
        hash_segments(r.INNER, 32, r.R, r.SEED, r.PUBLIC_ROOT, r.HEADER, r.SIGHASH),
        hash_segments(r.DIGEST, 30, r.R, r.SEED, r.INNER, packed_zeros(4)),
        slice_value(r.TREE, r.DIGEST, 170, 54, 8),
        slice_value(r.KEYPAIR, r.DIGEST, 231, 9, 4),
        emit(Op.JOIN, r.PREFIX, 5, r.PADDED_SEED, byte(0), r.TREE, byte(3), r.KEYPAIR),
        static_repeat(14,
            slice_value(r.INDICES, r.DIGEST, 0, 12, indexed=True),
            emit(Op.JOIN_BITS, r.INDICES, ITERATION, r.INDICES, 12, 4),
            emit(Op.PATH, STACK_DEST, r.PREFIX, r.INDICES, 128 + 12, widths, NEXT_ITEM)),
        hash_segments(r.NODE, 16, r.PADDED_SEED, byte(0), r.TREE, byte(4), r.KEYPAIR,
                      packed_zeros(8), stack_items(14)),
        static_repeat(layers,
            emit(Op.JOIN, r.ROOTS, 3, r.PADDED_SEED, ITERATION, r.TREE),
            digits(r.INDICES, r.NODE, 0, 4, 32),
            reduce_bytes(Reduction.L1, checksum, r.INDICES, 15, 2, broadcast=True),
            # FIPS 205 reads the three checksum nibbles most significant first.
            policy_op(PolicyOp.BYTEREV, checksum, checksum),
            digits(checksum, checksum, 4, 4, 3),
            emit(Op.JOIN, r.INDICES, 2, r.INDICES, checksum),
            wots,
            hash_segments(r.NODE, 16, r.ROOTS, byte(1), r.KEYPAIR, packed_zeros(8), stack_items(35)),
            emit(Op.JOIN, r.PREFIX, 3, r.ROOTS, byte(2), packed_zeros(4)),
            emit(Op.PATH, r.NODE, r.PREFIX, r.KEYPAIR, 9, widths, r.NODE),
            slice_value(r.KEYPAIR, r.TREE, 55, 9, 4),
            slice_value(r.TREE, r.TREE, 0, 55, 8)),
        check,
    ))
    return deque_program([(16, 35)], body)
