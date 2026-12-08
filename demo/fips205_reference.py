"""Independent FIPS 205 SHA2-128s verification trace for Script construction.

This follows FIPS 205 Algorithms 8, 11, 13, 17, and 20 and the SHA2
category-1 functions in Section 11.2.1. It accepts the Bitcoin profile's
32-byte message and fixed Pure context. Trace fields are witness hints;
an accepting Script must authenticate every field it uses.
"""

from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256


CONTEXT = b"Bitcoin/P2MR/SLH-DSA-SHA2-128s"
N = 16
SIGNATURE_BYTES = 7_856
SIGNATURE_PARTS = SIGNATURE_BYTES // N
FORS_TREES = 14
FORS_HEIGHT = 12
XMSS_LAYERS = 7
XMSS_HEIGHT = 9
WOTS_CHAINS = 35

WOTS_HASH = 0
WOTS_PK = 1
TREE = 2
FORS_TREE = 3
FORS_ROOTS = 4


@dataclass(frozen=True)
class FipsTrace:
    signature_parts: tuple[bytes, ...]
    digest: bytes
    fors_indices: tuple[int, ...]
    tree_addresses: tuple[bytes, ...]
    keypair_addresses: tuple[bytes, ...]
    fors_node_indices: tuple[tuple[bytes, ...], ...]
    xmss_node_indices: tuple[tuple[bytes, ...], ...]
    checksum_bytes: tuple[bytes, ...]
    wots_digits: tuple[tuple[int, ...], ...]
    computed_root: bytes
    valid: bool
    hash_calls: int
    sha256_blocks: int
    wots_rounds: int

    def wots_chain_counts(self, layers: int) -> tuple[int, int]:
        """Count hash rounds and nonempty chains in the selected lower layers."""
        if not 0 <= layers <= len(self.wots_digits):
            raise ValueError("invalid WOTS+ layer count")
        rounds = active = 0
        for digits in self.wots_digits[:layers]:
            for digit in digits:
                rounds += 15 - digit
                active += digit < 15
        return rounds, active


def _address(
    layer: int, tree: int, kind: int, keypair: int = 0,
    height_or_chain: int = 0, index_or_hash: int = 0,
) -> bytes:
    """Encode the 22-byte compressed SHA2 address from FIPS 205 Table 3."""
    if not (0 <= layer < 256 and 0 <= tree < 1 << 64
            and 0 <= kind < 256 and 0 <= keypair < 1 << 32
            and 0 <= height_or_chain < 1 << 32
            and 0 <= index_or_hash < 1 << 32):
        raise ValueError("FIPS address field out of range")
    result = (
        bytes([layer]) + tree.to_bytes(8, "big") + bytes([kind])
        + keypair.to_bytes(4, "big")
        + height_or_chain.to_bytes(4, "big")
        + index_or_hash.to_bytes(4, "big")
    )
    assert len(result) == 22
    return result


def _base_2b(data: bytes, width: int, count: int) -> tuple[int, ...]:
    if len(data) * 8 < width * count:
        raise ValueError("not enough bits for FIPS base_2b")
    value = int.from_bytes(data, "big")
    remaining = len(data) * 8
    result = []
    for _ in range(count):
        remaining -= width
        result.append((value >> remaining) & ((1 << width) - 1))
    return tuple(result)


def trace_standard(
    public_key: bytes, message: bytes, signature: bytes, *, context: bytes,
) -> FipsTrace:
    """Compute an exact Pure SHA2-128s root for an explicit FIPS context.

    This generic entry point permits comparison with independent standard
    vectors. Bitcoin Scripts should use ``trace_verify`` below, which fixes
    both the context and the 32-byte TapSighash message length.
    """
    if len(public_key) != 32 or len(context) > 255:
        raise ValueError("FIPS SHA2-128s needs a 32-byte key and short context")
    if len(signature) != SIGNATURE_BYTES:
        raise ValueError("SHA2-128s signature must be 7,856 bytes")

    parts = tuple(signature[i:i + N] for i in range(0, len(signature), N))
    assert len(parts) == SIGNATURE_PARTS == 491
    seed, public_root = public_key[:N], public_key[N:]
    r = parts[0]
    pure_message = b"\x00" + bytes([len(context)]) + context + message
    inner_preimage = r + seed + public_root + pure_message
    inner = sha256(inner_preimage).digest()
    digest = sha256(r + seed + inner + bytes(4)).digest()[:30]
    hash_calls = 2
    # The MGF1 input is always 68 bytes (two SHA-256 blocks with padding).
    sha256_blocks = (len(inner_preimage) + 9 + 63) // 64 + 2

    def addressed(kind: int, layer: int, tree: int, keypair: int,
                  height_or_chain: int, index_or_hash: int,
                  children: tuple[bytes, ...]) -> bytes:
        nonlocal hash_calls, sha256_blocks
        if any(len(child) != N for child in children):
            raise ValueError("FIPS hash child must be 16 bytes")
        preimage = (
            seed + bytes(48)
            + _address(layer, tree, kind, keypair,
                       height_or_chain, index_or_hash)
            + b"".join(children)
        )
        hash_calls += 1
        sha256_blocks += (len(preimage) + 9 + 63) // 64
        return sha256(preimage).digest()[:N]

    fors_indices = _base_2b(digest[:21], FORS_HEIGHT, FORS_TREES)
    tree = int.from_bytes(digest[21:28], "big") & ((1 << 54) - 1)
    leaf = int.from_bytes(digest[28:30], "big") & ((1 << XMSS_HEIGHT) - 1)

    fors_roots = []
    fors_node_indices = []
    for i, md_index in enumerate(fors_indices):
        index = (i << FORS_HEIGHT) + md_index
        field_hints = [index.to_bytes(4, "big")]
        node = addressed(FORS_TREE, 0, tree, leaf, 0, index,
                         (parts[1 + i * (FORS_HEIGHT + 1)],))
        for height in range(FORS_HEIGHT):
            sibling = parts[2 + i * (FORS_HEIGHT + 1) + height]
            left, right = (sibling, node) if index & 1 else (node, sibling)
            index >>= 1
            field_hints.append(index.to_bytes(4, "big"))
            node = addressed(FORS_TREE, 0, tree, leaf,
                             height + 1, index, (left, right))
        assert index == i
        fors_roots.append(node)
        fors_node_indices.append(tuple(field_hints))

    node = addressed(FORS_ROOTS, 0, tree, leaf, 0, 0,
                     tuple(fors_roots))
    tree_addresses = []
    keypair_addresses = []
    xmss_node_indices = []
    checksum_bytes = []
    wots_digits = []
    wots_rounds = 0
    position = 1 + FORS_TREES * (FORS_HEIGHT + 1)

    for layer in range(XMSS_LAYERS):
        if layer:
            leaf = tree & ((1 << XMSS_HEIGHT) - 1)
            tree >>= XMSS_HEIGHT
        tree_addresses.append(tree.to_bytes(8, "big"))
        keypair_addresses.append(leaf.to_bytes(4, "big"))

        message_digits = _base_2b(node, 4, 2 * N)
        checksum = sum(15 - digit for digit in message_digits)
        shifted_checksum = (checksum << 4).to_bytes(2, "big")
        checksum_digits = _base_2b(shifted_checksum, 4, 3)
        digits = message_digits + checksum_digits
        assert len(digits) == WOTS_CHAINS
        checksum_bytes.append(shifted_checksum)
        wots_digits.append(digits)

        chain_ends = []
        for chain, digit in enumerate(digits):
            value = parts[position + chain]
            for step in range(digit, 15):
                value = addressed(WOTS_HASH, layer, tree, leaf,
                                  chain, step, (value,))
                wots_rounds += 1
            chain_ends.append(value)

        node = addressed(WOTS_PK, layer, tree, leaf, 0, 0,
                         tuple(chain_ends))
        index = leaf
        field_hints = []
        for height in range(XMSS_HEIGHT):
            sibling = parts[position + WOTS_CHAINS + height]
            left, right = (sibling, node) if index & 1 else (node, sibling)
            index >>= 1
            field_hints.append(index.to_bytes(4, "big"))
            node = addressed(TREE, layer, tree, 0, height + 1,
                             index, (left, right))
        assert index == 0
        xmss_node_indices.append(tuple(field_hints))
        position += WOTS_CHAINS + XMSS_HEIGHT

    assert position == SIGNATURE_PARTS
    assert tree == 0
    return FipsTrace(
        signature_parts=parts,
        digest=digest,
        fors_indices=fors_indices,
        tree_addresses=tuple(tree_addresses),
        keypair_addresses=tuple(keypair_addresses),
        fors_node_indices=tuple(fors_node_indices),
        xmss_node_indices=tuple(xmss_node_indices),
        checksum_bytes=tuple(checksum_bytes),
        wots_digits=tuple(wots_digits),
        computed_root=node,
        valid=node == public_root,
        hash_calls=hash_calls,
        sha256_blocks=sha256_blocks,
        wots_rounds=wots_rounds,
    )


def trace_verify(public_key: bytes, message: bytes, signature: bytes) -> FipsTrace:
    """Trace the Bitcoin profile's fixed-context, 32-byte Pure signature."""
    if len(message) != 32:
        raise ValueError("Bitcoin profile needs a 32-byte TapSighash")
    return trace_standard(public_key, message, signature, context=CONTEXT)
