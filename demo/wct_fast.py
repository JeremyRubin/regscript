"""Stateless grouped-forest WCT spends with separate key generation and cold-signing costs."""

import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from fips205_spend import make_p2mr_transaction
from fixtures import load_vector
from register_fips205 import LITERAL, byte, emit
from register_vm import Op, STACK_LEAF_VERSION
from yukon_portable import _address, _be, _h, _tree
from yukon_wct import (
    BOTTOM_BYTES, N, SIBLING, TREES, WCT_END, WCT_HEIGHT, WCT_LANES, WCT_START_SUM,
    Hypertree, _digits_for_counter, _states, _subtree,
    compile_program, derive_keys, replay_spend, sign_forest, winternitz_tree,
)


@dataclass(frozen=True, kw_only=True)
class GroupedProfile(Hypertree):
    domain: bytes
    vector_file: str
    forest_trials_limit: int = 1 << 32

    @property
    def chain_end(self):
        return (1 << self.digit_bits) - 1

    @property
    def signature_bytes(self):
        upper_bytes = self.layers * (self.counter_bytes + self.lanes * N)
        return 2 * N + BOTTOM_BYTES + self.position_bits * N + upper_bytes


GROUPED = GroupedProfile(domain=b"Bitcoin/P2MR/WCT-fast/v2", vector_file="wct_fast_spend.json",
                         layers=3, height=15, lanes=33, digit_bits=4, target=260,
                         coordinate_bytes=2, context_bytes=17, forest_path_height=6, top_height=9)
COLD_SIGN = GroupedProfile(domain=b"Bitcoin/P2MR/WCT-fast/5x26/v1", vector_file="wct_cold_sign_spend.json",
                           layers=5, height=9, lanes=26, digit_bits=5, target=480, counter_bytes=2,
                           coordinate_bytes=2, context_bytes=17, forest_path_height=1, top_height=8,
                           forest_trials_limit=1 << 25)


def _context(seed, layer, tree, profile):
    return sha256(b"\x0e" + _address(seed, layer, tree)).digest()[:profile.context_bytes]


def upper_tree(key, context, height, leaf, profile):
    return winternitz_tree(key, context, leaf, height, (profile.chain_end,) * profile.lanes, context, bottom=False)


def public_key(master, profile=GROUPED):
    key, seed = derive_keys(master, profile.domain)
    context = _context(seed, profile.layers - 1, 0, profile)
    root, _ = upper_tree(key, context, profile.top_height, 0, profile)
    return _h(b"\x07" + seed + root)


def tree_compressions(height, lanes, end, profile):
    """Count one context, fresh HMAC starts, full chains, leaves and parents."""
    leaves = 1 << height
    address_bytes = 1 + profile.context_bytes + profile.coordinate_bytes
    endpoint_bytes = 1 + address_bytes + lanes * N
    endpoint_blocks = (endpoint_bytes + 9 + 63) // 64
    return 1 + leaves * (lanes * (4 + end) + endpoint_blocks) + (leaves - 1)


def keygen_compressions(profile):
    return 2 * 4 + tree_compressions(profile.top_height, profile.lanes, profile.chain_end, profile) + 1


def cold_sign_compressions(signature, profile):
    """Count the reference signer's padded SHA-256 blocks for its first-passing counters."""
    group_size = 1 << profile.forest_path_height
    forest = TREES * tree_compressions(WCT_HEIGHT, WCT_LANES, WCT_END, profile) + 2
    # Three HMACs derive the secret key, public seed and salt prefix.
    fixed = 3 * 4 + group_size * forest + 1 + (group_size - 1)
    fixed += TREES * (4 * WCT_LANES + WCT_START_SUM)
    forest_trials = 1 + int.from_bytes(signature[2 * N - 4:2 * N], "big")
    searches = 2 * forest_trials
    offset = 2 * N + BOTTOM_BYTES + profile.forest_path_height * N
    for layer in range(profile.layers):
        height = profile.top_height if layer == profile.layers - 1 else profile.height
        fixed += tree_compressions(height, profile.lanes, profile.chain_end, profile) + 4 * profile.lanes + profile.target
        searches += 1 + int.from_bytes(signature[offset:offset + profile.counter_bytes], "big")
        offset += profile.counter_bytes + N * (profile.lanes + height)
    return fixed, fixed + searches


def program(public_key, profile=GROUPED, *, packed=False):
    if len(public_key) != N:
        raise ValueError("expected a 16-byte public key")
    seed, child = 0, 7
    if packed:
        from register_encoding import hash_segments, verify_equal
        check = hash_segments(child, N, byte(7), seed, child) + verify_equal(child, public_key)
        return compile_program(profile, emit(Op.READ, seed, N), check, packed=True)
    check = (emit(Op.HASH, child, N, 3, byte(7), seed, child)
             + emit(Op.VERIFY_EQUAL, child, LITERAL, N) + public_key)
    return compile_program(profile, emit(Op.READ, seed, N), check)


def forest_group(key, seed, group, leaf, selected_root, profile):
    """Open the selected forest among those rooted at this group."""
    nodes = []
    for i in range(1 << profile.forest_path_height):
        if i == leaf:
            nodes.append(selected_root)
            continue
        position = group << profile.forest_path_height | i
        base = seed + _be(position, 8)
        roots = []
        for j in range(TREES):
            context = sha256(b"\x0d" + base + bytes([j])).digest()[:profile.context_bytes]
            root, _ = _subtree(key, context, 0, bottom=True, hashed_context=True)
            roots.append(root)
        nodes.append(_h(b"\x0c" + base + b"".join(roots)))
    prefix = sha256(b"\x0f" + seed + _be(group, 8)).digest()[:profile.context_bytes]
    return _tree(nodes, leaf, 0, prefix, profile.coordinate_bytes)


def _native_path(builder, kind, arguments, secrets, height):
    command = [str(Path(builder).resolve()), kind, *map(str, arguments)]
    opening = subprocess.run(command, input=secrets, stdout=subprocess.PIPE, check=True).stdout
    if len(opening) != (1 + height) * N:
        raise ValueError("native tree builder returned an incorrect opening length")
    return opening[:N], [opening[i:i + N] for i in range(N, len(opening), N)]


def sign(master, message, profile=GROUPED, *, builder=None):
    if builder is not None and profile != GROUPED:
        raise ValueError("the native fast builder implements the three-layer grouped profile")
    key, seed = derive_keys(master, profile.domain)
    pieces, forest, position = sign_forest(key, seed, message, context_bytes=profile.context_bytes,
                                          position_bits=profile.position_bits, max_trials=profile.forest_trials_limit)
    position, leaf = divmod(position, 1 << profile.forest_path_height)
    if builder is None:
        child, path = forest_group(key, seed, position, leaf, forest, profile)
    else:
        child, path = _native_path(builder, "fast-forest", (position, leaf), key + seed + forest,
                                   profile.forest_path_height)
    pieces.extend(path)
    for layer in range(profile.layers):
        height = profile.top_height if layer == profile.layers - 1 else profile.height
        position, leaf = divmod(position, 1 << height)
        context = _context(seed, layer, position, profile)
        address = b"\x04" + context + _be(leaf, profile.coordinate_bytes)
        counter, digits = _digits_for_counter(address, child, bits=profile.digit_bits,
                                             lanes=profile.lanes, target=profile.target,
                                             counter_bytes=profile.counter_bytes)
        pieces.append(counter)
        pieces.extend(_states(key, address, digits, bottom=False))
        if builder is None:
            child, path = upper_tree(key, context, height, leaf, profile)
        else:
            child, path = _native_path(builder, "fast-upper", (height, layer, position, leaf), key + seed, height)
        pieces.extend(path)
    return seed + b"".join(pieces)


def replay(record, profile=GROUPED):
    signature = bytes.fromhex(record["signature_hex"])
    if len(signature) != profile.signature_bytes:
        raise ValueError("incorrect fast WCT signature length")
    code = program(bytes.fromhex(record["public_key_hex"]), profile)
    result = replay_spend(code, signature, len(signature))
    fixed, total = cold_sign_compressions(signature, profile)
    result["measurements"].update(keygen_compressions=keygen_compressions(profile),
                                  cold_sign_fixed_compressions=fixed, cold_sign_compressions=total)
    return result


def make_vector(builder=None, *, profile=GROUPED):
    master = bytes(range(32))
    pk = public_key(master, profile)
    code = program(pk, profile)
    tx = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION, sibling_hash=SIBLING,
                               output_scriptpubkey=None)
    signature = sign(master, tx.context.digest(code, 0xffffffff), profile, builder=builder)
    record = dict(test_master_hex=master.hex(), public_key_hex=pk.hex(),
                  public_seed_hex=signature[:N].hex(), signature_hex=signature.hex())
    return {**record, **replay(record, profile)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true", help="regenerate the vector from the public test master")
    parser.add_argument("--tree-builder", type=Path, help="regenerate using the native wct_tree executable")
    parser.add_argument("--cold-sign", action="store_true", help="use the five-layer radix-32 profile")
    args = parser.parse_args()
    profile = COLD_SIGN if args.cold_sign else GROUPED
    if args.cold_sign and args.tree_builder:
        parser.error("use --cold-sign --generate to regenerate the five-layer vector in Python")
    if args.generate or args.tree_builder:
        print(json.dumps(make_vector(args.tree_builder, profile=profile), indent=2))
    else:
        stored = load_vector(profile.vector_file)
        result = replay(stored, profile)
        if any(stored[field] != value for field, value in result.items()):
            raise ValueError("signed spend differs from the published vector")
        print(json.dumps(result["measurements"], indent=2))
