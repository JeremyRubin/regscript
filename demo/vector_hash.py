"""Bounded lane mapping of SHA256V and its scalar counter-chain operation."""

from hashlib import sha256

from indexed_hash import HashResult, IndexedHashError, _charge, _check_prefix, _hash_cost, _rounds


def _map_lanes(prefix, items, width, size, *, address_fields, rounds, scalar, setup_items, debit):
    """Reserve work across all lanes, then dispatch with a common prefix and BE lane index."""
    if not 1 <= len(items) <= 64:
        raise IndexedHashError("vector lane count out of range")
    base_length = _check_prefix(prefix, width, size, children=0, fields=address_fields)
    segments = len(prefix) + address_fields + 1
    if segments > 64:
        raise IndexedHashError("too many vector hash segments")

    blocks = hash_work = 0
    for item, count in zip(items, rounds, strict=True):
        length = base_length + len(item)
        if len(item) > 520 or length > 1024:
            raise IndexedHashError("vector hash preimage exceeds bounds")
        lane_blocks, lane_work = _hash_cost(length, segments, count)
        blocks += lane_blocks
        hash_work += lane_work
    work = _charge(hash_work, setup_items, debit)

    calls = sum(rounds)
    if not calls:
        return HashResult(tuple(items), 0, 0, work)
    common = sha256(b"".join(prefix))
    outputs = []
    for lane, (item, count) in enumerate(zip(items, rounds, strict=True)):
        if not count:
            outputs.append(item)
            continue
        context = common.copy()
        context.update(lane.to_bytes(width, "big"))
        outputs.append(scalar(context, lane, item))
    return HashResult(tuple(outputs), calls, blocks, work)


def map_chains(prefix, starts, states, end, width, size, *, debit=None):
    """Map scalar CHAIN(P || BE(lane), state[lane], start[lane], end)."""
    if not 1 <= len(states) <= 64 or len(starts) != len(states):
        raise IndexedHashError("invalid vector chain dimensions")
    if not 1 <= width <= 8 or not 0 <= end <= 1 << (8 * width):
        raise IndexedHashError("vector chain endpoint exceeds address width")
    if any(len(state) != size for state in states):
        raise IndexedHashError("invalid vector chain state width")
    rounds = tuple(end - start for start in starts)
    if any(start < 0 or not 0 <= count <= 256 for start, count in zip(starts, rounds)):
        raise IndexedHashError("invalid vector chain range")

    def advance(context, lane, state):
        return _rounds(context, state, starts[lane], end, width, size)

    return _map_lanes(prefix, states, width, size, address_fields=2, rounds=rounds,
                      scalar=advance, setup_items=len(prefix) + 2 * len(states), debit=debit)


def map_hashes(prefix, items, width, size, *, debit=None):
    """Map SHA256V(P || BE(lane) || item[lane])[:size] to bounded, variable-size items."""
    if not 1 <= len(items) <= 64:
        raise IndexedHashError("vector lane count out of range")

    def digest(context, lane, item):
        context.update(item)
        return context.digest()[:size]

    return _map_lanes(prefix, items, width, size, address_fields=1, rounds=(1,) * len(items),
                      scalar=digest, setup_items=len(prefix) + len(items), debit=debit)
