"""Sign and replay the two-layer WCT Register Script self-transfer."""

import argparse
from dataclasses import replace
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from fixtures import load_vector
from fips205_spend import make_p2mr_transaction
from register_fips205 import LITERAL, emit
from register_vm import Op, STACK_LEAF_VERSION, policy_const
from yukon_portable import _address, _be
from yukon_wct import (
    BOTTOM_BYTES, N, SIBLING, Hypertree, _digits_for_counter,
    _states, compile_program, derive_keys, replay_spend, sign_forest,
)


PROFILE = b"Bitcoin/P2MR/WCT-compact/v1"
HEIGHT = 21
LAYERS = 2
LANES = 22
DIGIT_BITS = 6
TARGET = 1096
TREE = Hypertree(LAYERS, HEIGHT, LANES, DIGIT_BITS, TARGET, 3, 17)
RADIX128 = replace(TREE, lanes=19, digit_bits=7, target=1755)
VECTOR = "wct_compact_spend.json"
RADIX128_VECTOR = "wct_compact_radix128_spend.json"
KEY_DOMAINS = {TREE: PROFILE, RADIX128: b"Bitcoin/P2MR/WCT-compact/radix128/v2"}


def keys(master, tree=TREE):
    return derive_keys(master, KEY_DOMAINS[tree])


def program(seed, root, tree=TREE, *, packed=False):
    if len(seed) != N or len(root) != N:
        raise ValueError("expected a 16-byte public seed and a 16-byte root")
    if packed:
        from register_encoding import constant, verify_equal
        return compile_program(tree, constant(0, seed), verify_equal(7, root), packed=True)
    return compile_program(tree, policy_const(0, seed), emit(Op.VERIFY_EQUAL, 7, LITERAL, N) + root)


def build_tree(builder, key, seed, layer, tree_index, leaf, profile=TREE):
    """Request a public node heap or a single authentication path."""
    mode = ["compact-128"] if profile == RADIX128 else []
    result = subprocess.run([str(Path(builder).resolve()), *mode, str(HEIGHT), str(layer), str(tree_index), str(leaf)],
                            input=key + seed, stdout=subprocess.PIPE, check=True)
    expected = (2 << HEIGHT) if leaf == "all" else (1 + HEIGHT)
    if len(result.stdout) != N * expected:
        raise ValueError("tree builder returned an incorrect number of nodes")
    return result.stdout


def sign(builder, key, seed, heap, message, tree=TREE):
    if len(heap) != (2 << HEIGHT) * N:
        raise ValueError("invalid top tree size")
    pieces, child, position = sign_forest(key, seed, message, context_bytes=tree.context_bytes)
    for layer in range(LAYERS):
        position, leaf = divmod(position, 1 << HEIGHT)
        context = sha256(b"\x0e" + _address(seed, layer, position)).digest()[:tree.context_bytes]
        address = b"\x04" + context + _be(leaf, tree.coordinate_bytes)
        counter, digits = _digits_for_counter(address, child, bits=tree.digit_bits, lanes=tree.lanes,
                                              target=tree.target, counter_bytes=tree.counter_bytes)
        pieces.append(counter)
        pieces.extend(_states(key, address, digits, bottom=False))
        if layer == 0:
            opening = build_tree(builder, key, seed, layer, position, leaf, tree)
            child = opening[:N]
            pieces.append(opening[N:])
        else:
            slot = (1 << HEIGHT) + leaf
            while slot > 1:
                sibling = (slot ^ 1) * N
                pieces.append(heap[sibling:sibling + N])
                slot >>= 1
    return b"".join(pieces)


def replay(record, tree=TREE):
    code = program(bytes.fromhex(record["public_seed_hex"]), bytes.fromhex(record["public_root_hex"]), tree)
    signature = bytes.fromhex(record["signature_hex"])
    signature_bytes = N + BOTTOM_BYTES + LAYERS * (tree.counter_bytes + (HEIGHT + tree.lanes) * N)
    if len(signature) != signature_bytes:
        raise ValueError("incorrect WCT signature length")
    return replay_spend(code, signature, signature_bytes)


def make_vector(builder, tree=TREE):
    master = bytes(range(32))
    key, seed = keys(master, tree)
    heap = build_tree(builder, key, seed, 1, 0, "all", tree)
    root = heap[N:2 * N]
    code = program(seed, root, tree)
    tx = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION, sibling_hash=SIBLING,
                               output_scriptpubkey=None)
    signature = sign(builder, key, seed, heap, tx.context.digest(code, 0xffffffff), tree)
    record = dict(test_master_hex=master.hex(), public_seed_hex=seed.hex(),
                  public_root_hex=root.hex(), signature_hex=signature.hex())
    return {**record, **replay(record, tree)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--radix128", action="store_true", help="use the 19-lane upper codeword profile")
    parser.add_argument("--tree-builder", type=Path, help="regenerate the signed vector using this wct_tree executable")
    args = parser.parse_args()
    profile = RADIX128 if args.radix128 else TREE
    if args.tree_builder:
        print(json.dumps(make_vector(args.tree_builder, profile), indent=2))
    else:
        stored = load_vector(RADIX128_VECTOR if args.radix128 else VECTOR)
        result = replay(stored, profile)
        if any(stored[field] != value for field, value in result.items()):
            raise ValueError("signed spend differs from the published vector")
        print(json.dumps(result["measurements"], indent=2))
