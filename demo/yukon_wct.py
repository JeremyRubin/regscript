"""Five Winternitz forest openings and a fixed-sum hypertree on Register Script."""

import argparse
from dataclasses import dataclass
from hashlib import sha256
import hmac
import json

from fips205_spend import make_p2mr_transaction
from fixtures import load_vector
import register_encoding as enc
from register_fips205 import BYTE_UNITS, INDEX_BY_ITERATION, ITERATION, LITERAL, byte, emit, static_repeat
from register_policy import PolicyOp
from register_vm import Op, STACK_DEST, STACK_LEAF_VERSION, execute_register, hash_widths, policy_if, policy_op, stack_items
from script_vm import serialize_witness, tagged_hash
from witness_stream import pack_stream
from yukon_portable import _address, _advance, _be, _h, _prf, _tree


N = 16
TREES = 5
WCT_HEIGHT = 9
WCT_LANES = 5
WCT_DISTANCE = 37
WCT_END = 31
WCT_START_SUM = WCT_LANES * WCT_END - WCT_DISTANCE
HT_HEIGHT = 14
HT_LAYERS = 3
HT_LANES = 26
HT_BITS = 5
HT_END = (1 << HT_BITS) - 1
HT_SUM = 620
HT_COUNTER_BYTES = 4
BOTTOM_BYTES = TREES * (WCT_HEIGHT + WCT_LANES) * N
LAYER_BYTES = HT_COUNTER_BYTES + (HT_HEIGHT + HT_LANES) * N
SIGNATURE_BYTES = N + BOTTOM_BYTES + HT_LAYERS * LAYER_BYTES
PROFILE = b"Bitcoin/P2MR/Yukon-WCT5/v1"
VECTOR = "yukon_wct_spend.json"
SIBLING = tagged_hash(b"TapLeaf", bytes.fromhex("c0016a"))


def derive_keys(master, profile):
    if len(master) != 32:
        raise ValueError("expected a 32-byte master secret")
    return hmac.digest(master, profile + b"/secret", "sha256"), _prf(master, profile + b"/public")


def keys(master):
    return derive_keys(master, PROFILE)


def _field(data, offset, width):
    return (int.from_bytes(data, "big") >> (8 * len(data) - offset - width)) & ((1 << width) - 1)


def _states(key, address, steps, *, bottom):
    prf = (b"\x08" if bottom else b"\x09") + address
    return [_advance(address + bytes([i]), _prf(key, prf + bytes([i])), step)
            for i, step in enumerate(steps)]


def _subtree(key, base, leaf, *, bottom, hashed_context=False):
    height = WCT_HEIGHT if bottom else HT_HEIGHT
    steps = (WCT_END,) * WCT_LANES if bottom else (HT_END,) * HT_LANES
    prefix = base if hashed_context else (b"\x02" if bottom else b"\x06") + base
    return winternitz_tree(key, base, leaf, height, steps, prefix, bottom=bottom)


def winternitz_tree(key, base, leaf, height, steps, path_prefix, *, bottom):
    """Compute a tree with two-byte leaf and parent coordinates."""
    tag = b"\x01" if bottom else b"\x05"
    leaves = []
    for i in range(1 << height):
        address = (b"\x0b" if bottom else b"\x04") + base + _be(i, 2)
        leaves.append(_h(tag + address + b"".join(_states(key, address, steps, bottom=bottom))))
    return _tree(leaves, leaf, 0, path_prefix, 2)


def public_key(key, seed):
    if len(key) != 32 or len(seed) != N:
        raise ValueError("invalid secret or public seed length")
    root, _ = _subtree(key, _address(seed, HT_LAYERS - 1, 0), 0, bottom=False)
    return sha256(b"\x07" + seed + root).digest()


def _digits_for_counter(address, child, *, bits=HT_BITS, lanes=HT_LANES, target=HT_SUM,
                        counter_bytes=HT_COUNTER_BYTES):
    base = sha256(b"\x03" + address + child)
    # Sum the digits by counting each bit plane in the packed challenge.
    planes = tuple(sum(1 << (bits * j + b) for j in range(lanes)) for b in range(bits))
    for counter in range(1 << (8 * counter_bytes)):
        encoded = _be(counter, counter_bytes)
        trial = base.copy()
        trial.update(encoded)
        candidate = _field(trial.digest(), 0, bits * lanes)
        if sum((candidate & mask).bit_count() << b for b, mask in enumerate(planes)) == target:
            digits = [(candidate >> (i * bits)) & ((1 << bits) - 1) for i in reversed(range(lanes))]
            return encoded, digits
    raise ValueError("fixed-sum counter search exhausted")


def _message_challenge(key, seed, message, max_trials):
    prefix = _prf(key, b"\x0a" + seed + message)[:12]
    base = sha256(b"\x00" + seed + prefix)
    for counter in range(max_trials):
        encoded = _be(counter, 4)
        trial = base.copy()
        trial.update(encoded + message)
        digest = trial.digest()
        # The first 100 bits contain the four explicit digits of each tree.
        codes = int.from_bytes(digest[:13], "big") >> 4
        for _ in range(TREES):
            digits = codes & 0xfffff
            total = (digits & 31) + ((digits >> 5) & 31) + ((digits >> 10) & 31) + (digits >> 15)
            if not 0 <= WCT_START_SUM - total <= WCT_END:
                break
            codes >>= 20
        else:
            return prefix + encoded, digest
    raise ValueError("forest salt search exhausted")


def sign_forest(key, seed, message, *, context_bytes=0, position_bits=HT_HEIGHT * HT_LAYERS,
                max_trials=1 << 32):
    if len(key) != 32 or len(seed) != N or len(message) != 32:
        raise ValueError("invalid secret, public seed or signing message length")
    if not 1 <= max_trials <= 1 << 32:
        raise ValueError("invalid forest salt search limit")
    salt, digest = _message_challenge(key, seed, message, max_trials)
    position = _field(digest, 152, position_bits)
    base = seed + _be(position, 8)
    roots = []
    pieces = [salt]
    for tree in range(TREES):
        digits = [_field(digest, 20 * tree + 5 * j, 5) for j in range(4)]
        digits.append(WCT_START_SUM - sum(digits))
        leaf = _field(digest, 100 + WCT_HEIGHT * tree, WCT_HEIGHT)
        tree_base = base + bytes([tree])
        if context_bytes:
            tree_base = sha256(b"\x0d" + tree_base).digest()[:context_bytes]
        address = b"\x0b" + tree_base + _be(leaf, 2)
        pieces.extend(_states(key, address, digits, bottom=True))
        root, path = _subtree(key, tree_base, leaf, bottom=True, hashed_context=bool(context_bytes))
        roots.append(root)
        pieces.extend(path)
    child = _h(b"\x0c" + base + b"".join(roots))
    return pieces, child, position


def sign(key, seed, message):
    pieces, child, position = sign_forest(key, seed, message)
    for layer in range(HT_LAYERS):
        position, leaf = divmod(position, 1 << HT_HEIGHT)
        tree_base = _address(seed, layer, position)
        address = b"\x04" + tree_base + _be(leaf, 2)
        counter, digits = _digits_for_counter(address, child)
        pieces.append(counter)
        pieces.extend(_states(key, address, digits, bottom=False))
        child, path = _subtree(key, tree_base, leaf, bottom=False)
        pieces.extend(path)
    return b"".join(pieces)


def _distance(dst, src, pivot, width, packed):
    if packed:
        return enc.reduce_bytes(enc.Reduction.L1, dst, src, pivot, width, broadcast=True)
    return emit(Op.SUM_ABS, dst, src, pivot, width)


def checksum_chain(digits, state, value, address, *, packed=False):
    """Enforce the admissible codeword and advance lane four to its endpoint."""
    policy = enc.policy_op if packed else policy_op
    return b"".join((
        _distance(value, digits, 31, 8, packed),
        policy(PolicyOp.SUB, value, value, byte(WCT_DISTANCE - 31)),
        policy(PolicyOp.BYTEREV, value, value) if packed else b"",
        emit(Op.READ, state, N),
        enc.chain(STACK_DEST, state, value, 31, hash_widths(1, N), address, byte(4)) if packed else
        emit(Op.CHAIN, STACK_DEST, state, value, 31, hash_widths(1, N), 2, address, byte(4))))


@dataclass(frozen=True)
class Hypertree:
    layers: int
    height: int
    lanes: int
    digit_bits: int
    target: int
    coordinate_bytes: int
    context_bytes: int = 0
    forest_path_height: int = 0
    top_height: int | None = None
    counter_bytes: int = HT_COUNTER_BYTES

    @property
    def position_bits(self):
        top = self.height if self.top_height is None else self.top_height
        return self.forest_path_height + (self.layers - 1) * self.height + top


def compile_program(profile, load_seed, verify_root, *, packed=False):
    """Compile the forest and the profile’s Merkle authentication layers."""
    seed, salt, message, digest, pos, prefix, tree, child = range(8)
    leaf, address, digits, state, value, base = range(8, 14)
    widths = hash_widths(1, N)

    def hash_segments(dst, width, *parts):
        if packed:
            return enc.hash_segments(dst, width, *parts)
        return emit(Op.HASH, dst, width, len(parts), *parts)

    def slice_value(dst, flags, start, length, width):
        if packed:
            return enc.slice_value(dst, flags & 63, start, length, width,
                                   indexed=bool(flags & INDEX_BY_ITERATION), byte_units=bool(flags & BYTE_UNITS))
        return emit(Op.SLICE, dst, flags, start, length, width)

    def split(dst, src, offset, width, count):
        if packed:
            return enc.digits(dst, src, offset, width, count)
        return emit(Op.DIGITS, dst, src, offset, width, count)

    branch = enc.branch if packed else policy_if
    target = profile.target.to_bytes(2, "little" if packed else "big")
    verify_sum = enc.verify_equal(value, target) if packed else emit(Op.VERIFY_EQUAL, value, LITERAL, 2) + target

    def lanes(count, end):
        return static_repeat(count,
            slice_value(value, BYTE_UNITS | INDEX_BY_ITERATION | digits, 0, 1, 1),
            emit(Op.READ, state, N),
            enc.chain(STACK_DEST, state, value, end, widths, address, ITERATION) if packed else
            emit(Op.CHAIN, STACK_DEST, state, value, end, widths, 2, address, ITERATION))

    def merkle_path(*args):
        return enc.path(*args) if packed else emit(Op.PATH, *args)

    if profile.context_bytes:
        forest_context = hash_segments(tree, profile.context_bytes, byte(13), base, ITERATION)
        upper_context = hash_segments(tree, profile.context_bytes, byte(14), seed, ITERATION, pos)
        forest_path = upper_path = b""
        path_register = tree
    else:
        forest_context = emit(Op.JOIN, tree, 2, base, ITERATION)
        upper_context = emit(Op.JOIN, tree, 3, seed, ITERATION, pos)
        forest_path = emit(Op.JOIN, prefix, 2, byte(2), tree)
        upper_path = emit(Op.JOIN, prefix, 2, byte(6), tree)
        path_register = prefix

    forest = static_repeat(TREES,
        slice_value(leaf, INDEX_BY_ITERATION | digest, 100, WCT_HEIGHT, 2),
        slice_value(digits, INDEX_BY_ITERATION | digest, 0, 20, 3),
        split(digits, digits, 4, 5, 4),
        forest_context,
        emit(Op.JOIN, address, 3, byte(11), tree, leaf),
        lanes(4, 31),
        checksum_chain(digits, state, value, address, packed=packed),
        hash_segments(child, N, byte(1), address, stack_items(5)),
        forest_path,
        merkle_path(STACK_DEST, path_register, leaf, WCT_HEIGHT, hash_widths(2, N), child))

    forest_root_path = b""
    if profile.forest_path_height:
        height = profile.forest_path_height
        forest_root_path = b"".join((
            slice_value(leaf, pos, 64 - height, height, 2),
            slice_value(pos, pos, 0, 64 - height, 8),
            hash_segments(tree, profile.context_bytes, byte(15), seed, pos),
            merkle_path(child, tree, leaf, height, hash_widths(2, N), child)))

    def upper_merkle_path(height):
        return merkle_path(child, path_register, leaf, height, hash_widths(profile.coordinate_bytes, N), child)

    path = upper_merkle_path(profile.height)
    if profile.top_height is not None and profile.top_height != profile.height:
        # The last position already fits in top_height bits.
        policy = enc.policy_op if packed else policy_op
        last = policy(PolicyOp.EQUAL, value, ITERATION, byte(profile.layers - 1))
        path = last + branch(value, upper_merkle_path(profile.top_height), path)

    layers = static_repeat(profile.layers,
        slice_value(leaf, pos, 64 - profile.height, profile.height, profile.coordinate_bytes),
        slice_value(pos, pos, 0, 64 - profile.height, 8),
        upper_context,
        emit(Op.JOIN, address, 3, byte(4), tree, leaf),
        emit(Op.READ, value, profile.counter_bytes),
        hash_segments(digits, 17, byte(3), address, child, value),
        split(digits, digits, 0, profile.digit_bits, profile.lanes),
        _distance(value, digits, 0, 2, packed),
        verify_sum,
        lanes(profile.lanes, (1 << profile.digit_bits) - 1),
        hash_segments(child, N, byte(5), address, stack_items(profile.lanes)),
        upper_path, path)

    return b"".join((
        load_seed, emit(Op.READ, salt, N), enc.sighash(message, 0) if packed else emit(Op.SIGHASH, message, 0),
        hash_segments(digest, 32, byte(0), seed, salt, message),
        slice_value(pos, digest, 152, profile.position_bits, 8),
        emit(Op.JOIN, base, 2, seed, pos), forest,
        hash_segments(child, N, byte(12), base, stack_items(TREES)),
        forest_root_path, layers, verify_root))


def program(commitment, *, packed=False):
    if len(commitment) != 32:
        raise ValueError("expected a 32-byte commitment")
    seed, child = 0, 7
    profile = Hypertree(HT_LAYERS, HT_HEIGHT, HT_LANES, HT_BITS, HT_SUM, 2)
    if packed:
        verify = enc.hash_segments(child, 32, byte(7), seed, child) + enc.verify_equal(child, commitment)
        return compile_program(profile, emit(Op.READ, seed, N), verify, packed=True)
    verify = (emit(Op.HASH, child, 32, 3, byte(7), seed, child)
              + emit(Op.VERIFY_EQUAL, child, LITERAL, 32) + commitment)
    return compile_program(profile, emit(Op.READ, seed, N), verify)


def replay(record):
    code = program(bytes.fromhex(record["commitment_hex"]))
    seed = bytes.fromhex(record["public_seed_hex"])
    signature = bytes.fromhex(record["signature_hex"])
    if len(seed) != N or len(signature) != SIGNATURE_BYTES:
        raise ValueError("invalid seed or signature length")
    return replay_spend(code, seed + signature, len(signature))


def replay_spend(code, stream, signature_bytes, *, annex=None):
    tx = make_p2mr_transaction(code, annex, leaf_version=STACK_LEAF_VERSION, sibling_hash=SIBLING,
                               output_scriptpubkey=None)
    arguments = pack_stream(stream)
    result = execute_register(code, arguments, tx.control_block, sighash_context=tx.context, annex=annex)
    items = [*arguments, code, tx.control_block]
    if annex is not None:
        items.append(annex)
    wire = serialize_witness(items)
    stripped = tx.serialize()
    full = tx.serialize(wire)
    weight = len(full) + 3 * len(stripped)
    return dict(program_hex=code.hex(), sighash_hex=tx.context.digest(code, 0xffffffff).hex(),
                unsigned_transaction_hex=stripped.hex(), signed_transaction_hex=full.hex(),
                wtxid=sha256(sha256(full).digest()).digest()[::-1].hex(),
                script_pubkey_hex=tx.context.input_scriptpubkey.hex(), control_block_hex=tx.control_block.hex(),
                witness_sha256=sha256(wire).hexdigest(),
                measurements=dict(transaction_bytes=len(full), transaction_weight=weight,
                                  transaction_vbytes=(weight + 3) // 4, program_bytes=len(code),
                                  signature_bytes=signature_bytes, stream_bytes=len(stream),
                                  witness_bytes=len(wire), consumed_work=result.budget_spent,
                                  remaining_work=result.budget_remaining, dispatches=result.decoded_positions,
                                  hash_calls=result.hash_calls, compression_blocks=result.hash_compression_blocks))


def make_vector():
    master = bytes(range(32))
    key, seed = keys(master)
    commitment = public_key(key, seed)
    code = program(commitment)
    tx = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION, sibling_hash=SIBLING,
                               output_scriptpubkey=None)
    signature = sign(key, seed, tx.context.digest(code, 0xffffffff))
    record = dict(test_master_hex=master.hex(), public_seed_hex=seed.hex(),
                  commitment_hex=commitment.hex(), signature_hex=signature.hex())
    return {**record, **replay(record)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true", help="regenerate the deterministic signed P2MR fixture")
    if parser.parse_args().generate:
        print(json.dumps(make_vector(), indent=2))
    else:
        stored = load_vector(VECTOR)
        result = replay(stored)
        if any(stored[field] != value for field, value in result.items()):
            raise ValueError("signed spend differs from the published vector")
        print(json.dumps(result["measurements"], indent=2))
