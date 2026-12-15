"""Bounded, indexed SHA256 chains and binary authentication paths."""

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from hashlib import sha256


class IndexedHashError(ValueError):
    """An indexed hash operand falls outside the opcode bounds."""


@dataclass(frozen=True)
class HashResult:
    values: tuple[bytes, ...]
    calls: int
    blocks: int
    work: int


def _check_prefix(prefix: Sequence[bytes], width: int, size: int,
                  children: int, *, fields: int = 2) -> int:
    if not 1 <= width <= 8 or not 1 <= size <= 32:
        raise IndexedHashError("invalid counter or output width")
    if len(prefix) + fields + children > 64 or any(len(p) > 520 for p in prefix):
        raise IndexedHashError("invalid prefix vector")
    length = sum(map(len, prefix)) + fields * width + children * size
    if length > 1024:
        raise IndexedHashError("indexed hash preimage exceeds 1024 bytes")
    return length


def _hash_cost(length: int, segments: int, calls: int) -> tuple[int, int]:
    # Logical full-message blocks include SHA-256 padding on each call.
    blocks = calls * ((length + 72) // 64)
    return blocks, blocks + calls * ((segments + 7) // 8)


def _charge(hash_work: int, items: int, debit: Callable[[int], None] | None) -> int:
    work = 1 + (items + 7) // 8 + hash_work
    if debit is not None:
        debit(work)
    return work


def _rounds(context, state: bytes, start: int, end: int, width: int, size: int) -> bytes:
    for step in range(start, end):
        round_hash = context.copy()
        round_hash.update(step.to_bytes(width, "big"))
        round_hash.update(state)
        state = round_hash.digest()[:size]
    return state


def chain(prefix: Sequence[bytes], state: bytes, start: int, end: int,
          width: int, size: int, *, debit=None, prepared_prefix=False, declared=False) -> HashResult:
    """One state and one counter. The Script supplies the entire fixed prefix."""
    length = _check_prefix(prefix, width, size, 1, fields=1)
    calls = end - start
    if len(state) != size or not 0 <= calls <= 256:
        raise IndexedHashError("invalid scalar chain state or round count")
    if start < 0 or end > 1 << (8 * width):
        raise IndexedHashError("scalar chain address exceeds counter width")
    blocks, hash_work = _hash_cost(length, len(prefix) + 2, calls)
    if declared:
        hash_work = blocks + (max(calls - 1, 0) * len(prefix) + 7) // 8
    elif prepared_prefix:
        # Setup pays for the prefix vector. Each round consumes the prepared
        # state and two fixed-width fields, priced with its compression blocks.
        prefix_blocks = (length - width - size) // 64
        hash_work = blocks - max(0, calls - 1) * prefix_blocks
    work = _charge(hash_work, len(prefix) + 2, debit)
    if calls:
        state = _rounds(sha256(b"".join(prefix)), state, start, end, width, size)
    return HashResult((state,), calls, blocks, work)


def chainset(prefix: Sequence[bytes], starts: Sequence[int], states: Sequence[bytes],
             end: int, width: int, size: int, *,
             debit: Callable[[int], None] | None = None) -> HashResult:
    """Hash prefix || BE(i) || BE(step) || state for start[i] <= step < end."""
    length = _check_prefix(prefix, width, size, 1)
    lanes = len(states)
    if not 1 <= lanes <= 64 or len(starts) != lanes:
        raise IndexedHashError("invalid chain count")
    limit = 1 << (8 * width)
    if not 0 <= end <= limit:
        raise IndexedHashError("chain address exceeds counter width")
    if any(len(state) != size for state in states):
        raise IndexedHashError("invalid chain state width")
    if any(start < 0 or not 0 <= end - start <= 256 for start in starts):
        raise IndexedHashError("invalid number of chain rounds")
    calls = sum(end - start for start in starts)
    blocks, hash_work = _hash_cost(length, len(prefix) + 3, calls)
    work = _charge(hash_work, len(prefix) + 2 * lanes, debit)
    if calls == 0:
        return HashResult(tuple(states), calls, blocks, work)
    common = sha256(b"".join(prefix))
    outputs = []
    for lane, (start, state) in enumerate(zip(starts, states)):
        context = common.copy()
        context.update(lane.to_bytes(width, "big"))
        outputs.append(_rounds(context, state, start, end, width, size))
    return HashResult(tuple(outputs), calls, blocks, work)


def merkle_path(prefix: Sequence[bytes], index: int, node: bytes,
                siblings: Sequence[bytes], width: int, size: int, *,
                hash_leaf: bool = False, debit: Callable[[int], None] | None = None,
                declared=False) -> HashResult:
    """Fold leaf-to-root siblings using (height, absolute parent index) addresses."""
    length = _check_prefix(prefix, width, size, 2)
    depth = len(siblings)
    if depth > 128 or not 0 <= index < 1 << (8 * width):
        raise IndexedHashError("invalid path depth or index")
    if len(node) != size or any(len(sibling) != size for sibling in siblings):
        raise IndexedHashError("invalid path node width")
    if hash_leaf not in (False, True):
        raise IndexedHashError("invalid leaf hash flag")
    calls = depth + int(hash_leaf)
    blocks, hash_work = _hash_cost(length, len(prefix) + 4, depth)
    if hash_leaf:
        leaf_blocks, leaf_work = _hash_cost(length - size, len(prefix) + 3, 1)
        blocks += leaf_blocks
        hash_work += leaf_work
    if declared:
        hash_work = calls * ((length + 72) // 64 + 1)
    work = _charge(hash_work, len(prefix) + 1 + depth, debit)
    if calls == 0:
        return HashResult((node,), calls, blocks, work)
    common = sha256(b"".join(prefix))
    if hash_leaf:
        context = common.copy()
        context.update(bytes(width))
        context.update(index.to_bytes(width, "big"))
        context.update(node)
        node = context.digest()[:size]
    for height, sibling in enumerate(siblings, 1):
        left, right = (sibling, node) if index & 1 else (node, sibling)
        index >>= 1
        context = common.copy()
        context.update(height.to_bytes(width, "big"))
        context.update(index.to_bytes(width, "big"))
        context.update(left)
        context.update(right)
        node = context.digest()[:size]
    return HashResult((node,), calls, blocks, work)
