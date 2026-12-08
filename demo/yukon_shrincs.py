"""Independent SHA-256 verifier for the 2,844-byte SHRINCSPL-US submission.

Oracle domains, digit orders and wire parameters follow the public functional
specification of F5_2871 and F5d in Layr-Labs/shrincs.golf, revision
c6b04585b21696b6c6e74b82d114a3bcd08c503d.
All integers in the signature and in oracle requests use little-endian order.
"""

from functools import lru_cache
from hashlib import sha256
from typing import NamedTuple


SIGNATURE_BYTES = 2844
# Height, chain count, radix and digit sum from bottom to top.
LAYERS = ((10, 23, 36, 444), (10, 22, 43, 517), (9, 21, 52, 610), (8, 20, 69, 851))
FIRST_ROUND = ((6, 9, 10, 9), 12)
REGULAR_ROUND = ((7, 8, 8, 4), 11)
GUARDED_ROUND = ((5, 6, 7, 6, 7), 12)
TERMINAL_ROUND = ((5, 7, 11, 14), 17)
ROUND_SHAPES = ((FIRST_ROUND,) + (REGULAR_ROUND,) * 4 + (GUARDED_ROUND,)
                + (REGULAR_ROUND,) * 5 + (TERMINAL_ROUND,))
QUINT_MODULUS = 35 ** 177
OMITTED_PATH_BITS = {4: 15, 14: 15, 24: 15, 33: 15, 40: 16}


def _bits(value, offset, width):
    return (value >> offset) & ((1 << width) - 1)


def _le(value, size):
    return value.to_bytes(size, 'little')


def _uint(data):
    return int.from_bytes(data, 'little')


def _hash(request):
    return _uint(sha256(request).digest())


def _project(digest, bits):
    """Pack the low binary field followed by the radix-35 digit."""
    return _bits(digest, 0, bits) | (((digest >> 128) % 35) << bits)


class DecodedSignature(NamedTuple):
    chains: list[int]
    merkle: list[int]
    salt: int
    counters: tuple[int, ...]


def _decode(wire):
    tail = _uint(wire[2704:])
    top, quints = divmod(tail, QUINT_MODULUS)
    if top >= 1 << 210:
        return None
    middle = _uint(wire[2604:2704]) | (_bits(top, 0, 22) << 800)
    chains = []
    for index in range(136):
        quints, digit = divmod(quints, 35)
        low = _uint(wire[15 * index:15 * index + 15])
        chains.append(low | ((middle & 7) << 120) | (digit << 123))
        middle >>= 3

    merkle = []
    offset = 2040
    for index in range(41):
        # XMSS bottom siblings omit 15 low bits; its final top sibling omits 16.
        omitted = OMITTED_PATH_BITS.get(index, 0)
        size = 12 if omitted else 14
        width = 122 - omitted - 8 * size
        low = _uint(wire[offset:offset + size])
        node = (low | (_bits(middle, 0, width) << (8 * size))) << omitted
        quints, digit = divmod(quints, 35)
        merkle.append(node | (digit << 122))
        offset += size
        middle >>= width

    counters = tuple(_bits(top, 119 + 23 * i, width) for i, width in enumerate((23, 23, 23, 22)))
    return DecodedSignature(chains, merkle, _bits(top, 22, 97), counters)


@lru_cache(maxsize=None)
def _sum_counts(caps):
    """Counts of allowed tuples at each possible sum, for fixed profile caps."""
    if not caps:
        return (1,)
    suffix = _sum_counts(caps[1:])
    result = []
    ways = 0
    for total in range(len(suffix) + caps[0]):
        if total < len(suffix):
            ways += suffix[total]
        if total > caps[0]:
            ways -= suffix[total - caps[0] - 1]
        result.append(ways)
    return tuple(result)


def _count(caps, total):
    counts = _sum_counts(caps)
    return counts[total] if 0 <= total < len(counts) else 0


def _unrank(caps, total, rank):
    """Lexicographic unranking for bounded digits with an exact sum."""
    result = []
    for i, cap in enumerate(caps):
        for digit in range(min(cap, total) + 1):
            ways = _count(caps[i + 1:], total - digit)
            if rank < ways:
                result.append(digit)
                total -= digit
                break
            rank -= ways
    return result


def _wots_digits(count, radix, total, rank):
    # The dense codec ranks first by left-half sum, then by the two half ranks.
    left = (radix - 1,) * (count // 2)
    right = (radix - 1,) * (count - len(left))
    for split in range(max(0, total - sum(right)), min(total, sum(left)) + 1):
        right_count = _count(right, total - split)
        ways = _count(left, split) * right_count
        if rank < ways:
            a, b = divmod(rank, right_count)
            return _unrank(left, split, a) + _unrank(right, total - split, b)
        rank -= ways
    return None


def _challenge(message, salt):
    digest = _hash(_le(3, 16) + _le(salt, 16) + message)
    w0, w1, w2, w3 = (_bits(digest, i * 64, 64) for i in range(4))
    group2 = 375 * 240 ** 5
    group3 = 240 ** 4 * 1218 * 510
    if _bits(w0, 37, 11) >= 1209 or w2 >= 61777 * group2 or w3 >= 8950 * group3:
        return None
    regular = []
    w2, first_rank = divmod(w2 % group2, 375)
    for _ in range(5):
        w2, rank = divmod(w2, 240)
        regular.append(rank)
    w3 %= group3
    for _ in range(4):
        w3, rank = divmod(w3, 240)
        regular.append(rank)
    terminal_rank, guarded_rank = divmod(w3, 1218)
    ranks = [first_rank, *regular[:4], guarded_rank, *regular[4:], terminal_rank]
    edges = [_bits(w1, 4 * i, 4) for i in range(11)] + [_bits(w1, 44, 3)]
    return _bits(w0, 0, 37), _bits(w1, 47, 5), edges, ranks, w0 >> 48


def _chain_hash(header, tree, left, right=0):
    """Chain nodes keep their two radix-35 digits in separate request words."""
    request = (_le(header, 8) + _le(tree, 8) + _le(_bits(left, 0, 123), 16)
               + _le(_bits(right, 0, 123), 16) + _le(left >> 123, 8) + _le(right >> 123, 8))
    return _hash(request)


def _chain(header, step_shift, tree, node, start, end):
    for step in range(start, end):
        node = _project(_chain_hash(header | (step << step_shift), tree, node), 123)
    return node


def _ordered(index, node, sibling):
    return (sibling, node) if index & 1 else (node, sibling)


def _merkle_hash(header, tree, left, right):
    return _hash(_le(header, 8) + _le(tree, 8) + _le(left, 16) + _le(right, 16) + bytes(16))


def _bgs_root(signature, tree, top_leaf, edges, ranks):
    rows = []
    owner = top_leaf
    offset = 0
    for i, ((caps, total), edge, rank) in enumerate(zip(ROUND_SHAPES, edges, ranks)):
        guarded = i in (5, 11)
        nodes = signature.chains[offset:offset + len(caps)]
        digits = _unrank(caps, total, rank)
        rows.append((i << 8 | owner << 12, edge, caps, digits, nodes, guarded))
        owner = ((owner & 15) << 4) | edge
        offset += len(nodes)

    current = 0
    for address, edge, caps, digits, nodes, guarded in reversed(rows):
        guard = 0
        if guarded:
            header = 4 | address | (edge << 20)
            guard = _chain(header, 24, tree, nodes[0], caps[-1] - digits[-1], caps[-1])
            nodes = nodes[1:]
        current = _project(_chain_hash(8 | address | (edge << 20), tree, guard, current), 123)
        index = edge
        for depth in reversed(range(len(nodes))):
            prefix = 12 | address | (depth << 20)
            cap = caps[depth]
            own = _chain(prefix | (index << 23), 28, tree, current, 0, cap)
            sibling_header = prefix | ((index ^ 1) << 23)
            sibling = _chain(sibling_header, 28, tree, nodes[depth], cap - digits[depth], cap)
            left, right = _ordered(index, own, sibling)
            index >>= 1
            header = 16 | address | (depth << 20) | (index << 23)
            current = _project(_chain_hash(header, tree, left, right), 123)

    index = top_leaf
    left, right = _ordered(index, current, signature.chains[135])
    index >>= 1
    digest = _chain_hash(20 | (5 << 8) | (index << 12), tree, left, right)
    for level, sibling in zip((3, 2, 1, 0), signature.merkle[:4]):
        left, right = _ordered(index, _project(digest, 122), sibling)
        index >>= 1
        digest = _merkle_hash(20 | (level << 8) | (index << 12), tree, left, right)
    return digest


def _wots_leaf(address, tree, radix, digits, chains):
    request = bytearray(384)
    request[:8] = _le(28 | address | (tree << 24), 8)
    overflow = 0
    for i, (digit, node) in enumerate(zip(digits, chains)):
        endpoint = _chain(24 | address | (i << 24), 32, tree, node, digit, radix - 1)
        request[8 + 16 * i:24 + 16 * i] = _le(_bits(endpoint, 0, 128), 16)
        overflow |= (endpoint >> 128) << i
    request[-8:] = _le(overflow, 8)
    return _project(_hash(request), 122)


def verify(public_key: bytes, message: bytes, signature: bytes) -> bool:
    """Verify a 2,844-byte signature for exactly the given 32-byte message."""
    if len(public_key) != 16 or len(message) != 32 or len(signature) != SIGNATURE_BYTES:
        return False
    decoded = _decode(signature)
    if decoded is None:
        return False
    schedule = _challenge(message, decoded.salt)
    if schedule is None:
        return False
    position, top_leaf, edges, ranks, gate = schedule
    digest = _bgs_root(decoded, position, top_leaf, edges, ranks)
    chain_index = 49
    path_index = 4
    for layer, (height, count, radix, total) in enumerate(LAYERS):
        leaf = _bits(position, 0, height)
        position >>= height
        address = (layer << 8) | (leaf << 12)
        header = 36 | address | (decoded.counters[layer] << 24)
        challenge = _hash(_le(header, 8) + _le(position, 8) + _le(digest, 32) + bytes(16))
        value = _project(challenge, 122)
        if value == 0:
            return False
        rank, carry = divmod(value - 1, 1 << 15)
        digits = _wots_digits(count, radix, total, rank)
        if digits is None:
            return False
        chains = decoded.chains[chain_index:chain_index + count]
        current = _wots_leaf(address, position, radix, digits, chains)
        path = decoded.merkle[path_index:path_index + height]
        path[0] |= carry
        if layer == 3:
            path[-1] |= gate
        for level, sibling in enumerate(path, 1):
            left, right = _ordered(leaf, current, sibling)
            leaf >>= 1
            header = 32 | (layer << 8) | (level << 12) | (leaf << 16)
            digest = _merkle_hash(header, position, left, right)
            current = _project(digest, 122)
        chain_index += count
        path_index += height
    return _le(current, 16) == public_key
