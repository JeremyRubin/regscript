"""Reference signer for the RING signature BIP and its design studies."""

from hashlib import sha256
import hmac

from layered_ring_program import (
    BLOCK_SUM, CHAIN_END, CHALLENGE_DOMAIN, DEPTH, N, PATH_DEPTH, RETRY_THRESHOLD,
    TWO_LAYER, WIDTH, ring_domain,
)
from script_vm import encode_script_num
from yukon_portable import _address, _advance, _h, _prf, _tree
from yukon_wct import _field, _states


def _decode_challenge(digest):
    if int.from_bytes(digest[:4], "little") >= RETRY_THRESHOLD:
        return None
    start = _field(digest, 65, 8) + (_field(digest, 73, 6) << 8)
    if start >= WIDTH:
        return None
    # The digest lists depth blocks and branch bits in verification order.
    depths = []
    for block in range((DEPTH + 1) // 5):
        offset = 123 + 10 * block
        first = _field(digest, offset, 5)
        second = _field(digest, offset + 5, 5)
        if first >= 25 or second >= 25:
            return None
        digits = (*divmod(first, 5), *divmod(second, 5))
        last = BLOCK_SUM - sum(digits)
        if not 0 <= last <= CHAIN_END:
            return None
        depths.extend((*digits, last))
    directions = [_field(digest, 79 + i, 1) for i in reversed(range(DEPTH))]
    return _field(digest, 32, 33), start, directions, depths[::-1]


def _ring_opening(key, seed, position, start, directions, depths):
    context = ring_domain(seed) + position.to_bytes(5, "big")
    # Derive the route from the paper's formula independently of the Script table.
    offsets = [pow(2, -layer, WIDTH) for layer in range(DEPTH)]
    route = [start]
    for direction, offset in zip(directions, offsets):
        route.append((route[-1] + direction * offset) % WIDTH)

    terminal = route[-1]
    opening = [terminal.to_bytes(2, "little")]
    node_indices = [encode_script_num(index) for index in range(WIDTH)]
    nodes = []
    for index, encoded in enumerate(node_indices):
        secret = _prf(key, b"\x00" + context + encoded)
        prefix = b"\x01" + context + encoded
        if index == terminal:
            opening.append(_advance(prefix, secret, CHAIN_END - depths[-1]))
        nodes.append(_h(b"\x02" + context + encoded + _advance(prefix, secret, CHAIN_END)))

    for height, layer in enumerate(reversed(range(DEPTH))):
        offset = offsets[layer]
        sibling = (route[layer] + (1 - directions[layer]) * offset) % WIDTH
        chain_prefix = b"\x03" + context + bytes([height])
        opening.append(_advance(chain_prefix + node_indices[sibling], nodes[sibling],
                                CHAIN_END - depths[layer]))
        endpoints = [_advance(chain_prefix + index, node, CHAIN_END)
                     for index, node in zip(node_indices, nodes)]
        parent_prefix = b"\x04" + context + bytes([height])
        nodes = [_h(parent_prefix + encoded + endpoints[index] + endpoints[(index + offset) % WIDTH])
                 for index, encoded in enumerate(node_indices)]

    # Pad the top ring to the Merkle tree's power-of-two width.
    nodes.extend(_h(b"\x06" + context + encode_script_num(index))
                 for index in range(WIDTH, 1 << PATH_DEPTH))
    root, siblings = _tree(nodes, start, 0, b"\x05" + context, 2)
    return root, b"".join(opening + siblings)


def _upper_tree(key, context, leaf, height, tree):
    endpoints = ((1 << tree.digit_bits) - 1,) * tree.lanes
    leaves = []
    for index in range(1 << height):
        address = b"\x04" + context + index.to_bytes(tree.coordinate_bytes, "big")
        states = _states(key, address, endpoints, bottom=False)
        leaves.append(_h(b"\x05" + address + b"".join(states)))
    return _tree(leaves, leaf, 0, context, tree.coordinate_bytes)


def public_root(key, upper_seed, tree=TWO_LAYER):
    """Compute the upper root committed in the output before signing."""
    if len(key) != 32 or len(upper_seed) != 16:
        raise ValueError("expected a 32-byte key and a 16-byte upper seed")
    context = b"\x0e" + _address(upper_seed, tree.layers - 1, 0)
    root, _ = _upper_tree(key, context, 0, tree.top_height or tree.height, tree)
    return root


def _wots_opening(key, address, child, tree):
    prefix = b"\x03" + address + child
    padding = tree.lanes * tree.digit_bits - 8 * N
    mask = (1 << tree.digit_bits) - 1
    for trial in range(1 << 32):
        counter = trial.to_bytes(4, "big")
        packed = int.from_bytes(_h(prefix + counter), "big") << padding
        digits = [(packed >> (tree.digit_bits * i)) & mask for i in reversed(range(tree.lanes))]
        if sum(digits) == tree.target:
            return [counter, *_states(key, address, digits, bottom=False)]
    raise ValueError("layered-ring Winternitz counter exhausted")


def sign(key, ring_seed, upper_seed, message, tree=TWO_LAYER):
    """Sign under a key dedicated to this profile and one fixed pair of public seeds."""
    if len(key) != 32 or len(ring_seed) != 16 or len(upper_seed) != 16 or len(message) != 32:
        raise ValueError("expected a 32-byte key, two 16-byte public seeds and a 32-byte digest")
    randomizer = _prf(key, b"LR8/randomizer/v1" + message)
    prefix = CHALLENGE_DOMAIN + ring_seed + randomizer
    for trial in range(1 << 32):
        counter = trial.to_bytes(4, "big")
        fields = _decode_challenge(sha256(prefix + counter + message).digest())
        if fields is not None:
            break
    else:
        raise ValueError("layered-ring challenge counter exhausted")

    position, start, directions, depths = fields
    ring_key = hmac.digest(key, b"LR8/bottom-master/v1", "sha256")
    child, opening = _ring_opening(ring_key, ring_seed, position, start, directions, depths)
    parts = [randomizer, counter, opening]
    for layer in range(tree.layers):
        height = tree.top_height if tree.top_height is not None and layer == tree.layers - 1 else tree.height
        position, leaf = divmod(position, 1 << height)
        context = b"\x0e" + _address(upper_seed, layer, position)
        address = b"\x04" + context + leaf.to_bytes(tree.coordinate_bytes, "big")
        parts.extend(_wots_opening(key, address, child, tree))
        child, path = _upper_tree(key, context, leaf, height, tree)
        parts.extend(path)
    return b"".join(parts)
