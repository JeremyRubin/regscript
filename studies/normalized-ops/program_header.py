"""Study of committed compute contributions in decoded RegScript programs."""

from collections.abc import Iterable
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "demo"))
from inline_repeat import MAX_BLOCK_WEIGHT
from register_deque import MAX_BANKS, uint
from register_vm import _Reader


CONTRIBUTION_FLAG = 0x80
BLOCK_COMPUTE_LIMIT = 4_000_000


def decode_header(program: bytes) -> int | None:
    """Read the bank-count byte and optional contribution, leaving the directory unread."""
    if not isinstance(program, bytes) or not 0 < len(program) <= MAX_BLOCK_WEIGHT:
        raise ValueError("invalid decoded RegScript program")
    reader = _Reader(program, 0, len(program))
    first = reader.byte()
    if (first & 0x7f) > MAX_BANKS:
        raise ValueError("invalid RegScript bank count")
    contribution = None
    if first & CONTRIBUTION_FLAG:
        contribution = reader.routine_uint()
        if contribution > BLOCK_COMPUTE_LIMIT:
            raise ValueError("contribution exceeds block compute limit")
    if reader.pos == len(program):
        raise ValueError("missing RegScript directory")
    return contribution


def encode_header(program: bytes, contribution: int | None) -> bytes:
    """Set the contribution on an ordinary headerless program before funding the leaf."""
    if decode_header(program) is not None:
        raise ValueError("source program already declares a contribution")
    if contribution is None:
        return program
    if type(contribution) is not int or not 0 <= contribution <= BLOCK_COMPUTE_LIMIT:
        raise ValueError("invalid compute contribution")
    amount = uint(contribution)
    if len(program) + len(amount) > MAX_BLOCK_WEIGHT:
        raise ValueError("oversize decoded RegScript program")
    return bytes([program[0] | CONTRIBUTION_FLAG]) + amount + program[1:]


def transaction_reservation(inputs: Iterable[tuple[int, bytes | None]]) -> int:
    """Sum input contributions once for a transaction that uses this meter.

    Each pair supplies the physical serialized input witness size and either an
    authenticated, decoded 0xda program, or None for a default-only input.
    Transport, commitment checks and the block's physical limit are separate.
    """
    total = 0
    participating = False
    for witness_size, program in inputs:
        if type(witness_size) is not int or not 0 <= witness_size <= MAX_BLOCK_WEIGHT:
            raise ValueError("invalid physical witness size")
        contribution = None
        if program is not None:
            participating = True
            contribution = decode_header(program)
        total += 164 + witness_size if contribution is None else contribution
    if not participating:
        return 0
    if total > BLOCK_COMPUTE_LIMIT:
        raise ValueError("pooled reservation exceeds block compute limit")
    return total
