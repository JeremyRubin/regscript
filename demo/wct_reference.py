"""Independent public recovery for the WCT5 Register Script test vectors."""

from hashlib import sha256
from io import BytesIO


def _fields(digest, offset, width, count):
    """Read count consecutive fields, MSB first, without byte alignment."""
    bits = int.from_bytes(digest, "big")
    first = 8 * len(digest) - offset - width
    return [(bits >> (first - i * width)) % (1 << width) for i in range(count)]


def chain_end(address, lane, start, state, last=31):
    for j in range(start, last):
        state = sha256(address + bytes((lane, j)) + state).digest()[:16]
    return state


def _open_tree(stream, address, digits, prefix, index, height, tag, last, coord_bytes):
    endpoints = b"".join(chain_end(address, i, digit, stream.read(16), last)
                         for i, digit in enumerate(digits))
    node = sha256(tag + address + endpoints).digest()[:16]
    return _fold_path(stream, node, prefix, index, height, coord_bytes)


def _fold_path(stream, node, prefix, index, height, coord_bytes):
    for level in range(1, height + 1):
        sibling = stream.read(16)
        children = sibling + node if index & 1 else node + sibling
        index //= 2
        parent = level.to_bytes(coord_bytes, "big") + index.to_bytes(coord_bytes, "big")
        node = sha256(prefix + parent + children).digest()[:16]
    return node


def recover_root(seed, message, signature, *, layers, height, lanes, bits, digit_sum,
                 hashed_addresses=False, top_height=None, graft_height=0, counter_bytes=4):
    """Recover the 16-byte public root from a raw signature and the public profile."""
    heights = (height,) * (layers - 1) + (height if top_height is None else top_height,)
    position_bits = sum(heights) + graft_height
    signature_bytes = 16 + 5 * (5 + 9) * 16 + 16 * position_bits + layers * (counter_bytes + 16 * lanes)
    if len(seed) != 16 or len(message) != 32 or len(signature) != signature_bytes:
        return None
    stream = BytesIO(signature)
    digest = sha256(b"\x00" + seed + stream.read(16) + message).digest()
    leaves = _fields(digest, 100, 9, 5)
    position, = _fields(digest, 152, position_bits, 1)
    base = seed + position.to_bytes(8, "big")
    roots = []
    for tree, leaf in enumerate(leaves):
        digits = _fields(digest, 20 * tree, 5, 4)
        checksum = 118 - sum(digits)
        if not 0 <= checksum <= 31:
            return None
        subtree = base + bytes((tree,))
        if hashed_addresses:
            subtree = sha256(b"\x0d" + subtree).digest()[:17]
        path_prefix = subtree if hashed_addresses else b"\x02" + subtree
        address = b"\x0b" + subtree + leaf.to_bytes(2, "big")
        roots.append(_open_tree(stream, address, [*digits, checksum], path_prefix,
                                leaf, 9, b"\x01", 31, 2))
    child = sha256(b"\x0c" + base + b"".join(roots)).digest()[:16]
    if graft_height:
        position, graft_leaf = divmod(position, 1 << graft_height)
        graft_context = sha256(b"\x0f" + seed + position.to_bytes(8, "big")).digest()[:17]
        child = _fold_path(stream, child, graft_context, graft_leaf, graft_height, 2)
    coord_bytes = (max(heights) + 7) // 8
    for layer, height in enumerate(heights):
        position, leaf = divmod(position, 1 << height)
        subtree = seed + bytes((layer,)) + position.to_bytes(8, "big")
        if hashed_addresses:
            subtree = sha256(b"\x0e" + subtree).digest()[:17]
        path_prefix = subtree if hashed_addresses else b"\x06" + subtree
        address = b"\x04" + subtree + leaf.to_bytes(coord_bytes, "big")
        digest = sha256(b"\x03" + address + child + stream.read(counter_bytes)).digest()
        digits = _fields(digest, 0, bits, lanes)
        if sum(digits) != digit_sum:
            return None
        child = _open_tree(stream, address, digits, path_prefix, leaf, height,
                           b"\x05", (1 << bits) - 1, coord_bytes)
    return child
