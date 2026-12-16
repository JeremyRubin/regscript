"""A sparse graph signature and constant-sum hypertree on P2MR Register Script."""

import argparse
from hashlib import sha256
import hmac
import json

from compare_fips205 import funding_annex
from fips205_spend import make_p2mr_transaction
from fixtures import load_vector
from register_deque import BankOp, bank_op
from register_fips205 import BYTE_UNITS, INDEX_BY_ITERATION, ITERATION, byte, emit, static_repeat
from register_policy import PolicyOp
from register_vm import (
    register_witness_for_work, Op, STACK_LEAF_VERSION, execute_register, hash_widths,
    policy_const, policy_if, policy_op,
)
from script_vm import serialize_witness, tagged_hash
from witness_stream import pack_stream
from yukon_portable import (
    CHAINS, COUNTER_BYTES, HEIGHT, LAYERS, N, hypertree_program, public_key, sign_hypertree,
)


ROWS = 12
ROW_HEIGHT = 4
TOP_HEIGHT = 5
BOTTOM_BYTES = N * (ROWS * (1 + ROW_HEIGHT) + TOP_HEIGHT)
SIGNATURE_BYTES = N + BOTTOM_BYTES + LAYERS * (COUNTER_BYTES + N * (CHAINS + HEIGHT))
VERIFICATION_WORK = 5002
VECTOR = "yukon_register_spend.json"
PROFILE = b"Bitcoin/P2MR/Yukon-graph/v1"
SIBLING = tagged_hash(b"TapLeaf", bytes.fromhex("c0016a"))  # OP_RETURN, leaf version c0


def keys(master):
    """Use disjoint secret and public seeds for this signature construction."""
    if len(master) != 32:
        raise ValueError("expected a 32-byte master secret")
    key = hmac.digest(master, PROFILE + b"/secret", "sha256")
    seed = hmac.digest(master, PROFILE + b"/public", "sha256")[:N]
    return key, seed


def _node(data):
    return sha256(data).digest()[:N]


def _chain(prefix, value, stop):
    for step in range(stop):
        value = _node(prefix + bytes([step]) + value)
    return value


def _choices(digest):
    leaves = int.from_bytes(digest[22:28], "big")
    owner = digest[28] >> 3
    choices = []
    for row in range(ROWS):
        leaf = (leaves >> (4 * (ROWS - 1 - row))) & 15
        digits = tuple((digest[row] >> shift) & 3 for shift in (6, 4, 2, 0))
        choices.append((owner, leaf, digits))
        owner = ((owner & 15) << 4) | leaf
    return choices


def _owner_root(key, address, owner, children, opening):
    """Compute one owner's tree, optionally retaining one signature path."""
    leaf_index, digits = opening if opening is not None else (None, ())
    nodes = []
    proof = []
    for leaf in range(16):
        leaf_address = address + bytes([leaf])
        secret = hmac.digest(key, b"\x10" + leaf_address, "sha256")[:N]
        guard_prefix = b"\x0b" + leaf_address
        guard = _chain(guard_prefix, secret, 12)
        if leaf == leaf_index:
            proof.append(_chain(guard_prefix, secret, 12 - sum(digits)))
        child = children[((owner & 15) << 4) | leaf]
        nodes.append(_node(b"\x0c" + leaf_address + guard + child))
    for height in range(ROW_HEIGHT):
        edge_prefix = b"\x0d" + address + bytes([height])
        if leaf_index is not None:
            sibling = (leaf_index >> height) ^ 1
            proof.append(_chain(edge_prefix + bytes([sibling]), nodes[sibling], digits[height]))
        ends = [_chain(edge_prefix + bytes([index]), node, 3) for index, node in enumerate(nodes)]
        merge_prefix = b"\x0e" + address + bytes([height])
        nodes = [_node(merge_prefix + bytes([i // 2]) + ends[i] + ends[i + 1])
                 for i in range(0, len(ends), 2)]
    return nodes[0], proof


def bottom_open(key, seed, position, digest):
    choices = _choices(digest)
    base = seed + position.to_bytes(8, "big")
    children = [bytes(N)] * 256
    proof = []
    for row in reversed(range(ROWS)):
        selected_owner, leaf, digits = choices[row]
        roots = []
        for owner in range(32 if row == 0 else 256):
            address = base + bytes([row, owner])
            opening = (leaf, digits) if owner == selected_owner else None
            root, path = _owner_root(key, address, owner, children, opening)
            roots.append(root)
            proof.extend(path)
        children = roots
    index = choices[0][0]
    for height in range(1, TOP_HEIGHT + 1):
        proof.append(children[index ^ 1])
        index >>= 1
        prefix = b"\x0f" + base + bytes([height])
        children = [_node(prefix + bytes([i // 2]) + children[i] + children[i + 1])
                    for i in range(0, len(children), 2)]
    return children[0], b"".join(proof)


def sign(key, seed, message):
    if len(key) != 32 or len(seed) != N or len(message) != 32:
        raise ValueError("invalid secret, public seed or transaction digest length")
    salt = hmac.digest(key, b"\x0a" + seed + message, "sha256")[:N]
    digest = sha256(b"\x00" + seed + salt + message).digest()
    position = int.from_bytes(digest[17:22], "big")
    child, opening = bottom_open(key, seed, position, digest)
    return salt + opening + sign_hypertree(key, seed, position, child)


def bottom_program(*, declared=False):
    seed, digest, position, packet, address, child = 0, 3, 4, 5, 6, 7
    index, digits, digit, sibling, even, parent, other = range(8, 15)
    width = hash_widths(1, N)
    # Save the public graph walk in forward order. Open its nodes in reverse.
    addresses = static_repeat(ROWS,
        emit(Op.SLICE, index, INDEX_BY_ITERATION | digest, 176, 4, 1),
        emit(Op.SLICE, digits, BYTE_UNITS | INDEX_BY_ITERATION | digest, 0, 1, 1),
        emit(Op.JOIN, packet, 4, ITERATION, parent, index, digits),
        bank_op(BankOp.PUSH, 1, packet) if declared else policy_op(PolicyOp.TOALT, 0, packet),
        emit(Op.SLICE, parent, parent, 4, 4, 1),
        emit(Op.JOIN_BITS, parent, parent, index, 4, 1))

    def merge(left, right):
        return emit(Op.HASH, child, N, 6, byte(14), address, ITERATION, parent, left, right)

    edges = static_repeat(ROW_HEIGHT,
        emit(Op.SLICE, digit, BYTE_UNITS | INDEX_BY_ITERATION | digits, 0, 1, 1),
        emit(Op.SLICE, even, index, 7, 1, 1),
        policy_op(PolicyOp.NOT, even, even),
        emit(Op.SLICE, parent, index, 0, 7, 1),
        emit(Op.JOIN_BITS, other, parent, even, 1, 1),
        emit(Op.CHAIN, child, child, byte(0), 3, width, 4, byte(13), address, ITERATION, index),
        emit(Op.READ, sibling, N),
        emit(Op.CHAIN, sibling, sibling, digit, 3, width, 4, byte(13), address, ITERATION, other),
        policy_if(even, merge(child, sibling), merge(sibling, child)),
        policy_op(PolicyOp.MOVE, index, parent))

    rows = static_repeat(ROWS,
        bank_op(BankOp.POP, 1, packet) if declared else policy_op(PolicyOp.FROMALT, packet),
        emit(Op.SLICE, address, BYTE_UNITS | packet, 0, 2, 2),
        emit(Op.JOIN, address, 3, seed, position, address),
        emit(Op.SLICE, index, BYTE_UNITS | packet, 2, 1, 1),
        emit(Op.DIGITS, digits, packet, 24, 2, 4),
        emit(Op.SUM_ABS, digit, digits, 3, 1),
        emit(Op.READ, sibling, N),
        emit(Op.CHAIN, sibling, sibling, digit, 12, width, 3, byte(11), address, index),
        emit(Op.HASH, child, N, 5, byte(12), address, index, sibling, child),
        edges)
    return b"".join((
        emit(Op.SLICE, parent, digest, 224, 5, 1), addresses, policy_const(child, bytes(N)), rows,
        emit(Op.SLICE, index, digest, 224, 5, 1),
        emit(Op.JOIN, address, 3, byte(15), seed, position),
        emit(Op.PATH, child, address, index, TOP_HEIGHT, width, child)))


def program(commitment, *, declared=False):
    return b"".join((
        emit(Op.READ, 0, N), emit(Op.READ, 1, N), emit(Op.SIGHASH, 2, 0),
        emit(Op.HASH, 3, 32, 4, byte(0), 0, 1, 2),
        emit(Op.SLICE, 4, BYTE_UNITS | 3, 17, 5, 8),
        bottom_program(declared=declared), hypertree_program(commitment)))


def _transaction(code, annex):
    return make_p2mr_transaction(code, annex, leaf_version=STACK_LEAF_VERSION, sibling_hash=SIBLING)


def replay(record):
    seed = bytes.fromhex(record["public_seed_hex"])
    commitment = bytes.fromhex(record["commitment_hex"])
    signature = bytes.fromhex(record["signature_hex"])
    if len(seed) != N or len(signature) != SIGNATURE_BYTES:
        raise ValueError("incorrect public seed or signature length")
    code = program(commitment)
    arguments = pack_stream(seed + signature)
    annex = b"\x50" + bytes(record["annex_bytes"] - 1)
    tx = _transaction(code, annex)
    result = execute_register(code, arguments, tx.control_block, sighash_context=tx.context, annex=annex)
    items = [*arguments, code, tx.control_block]
    natural = len(serialize_witness(items))
    wire = serialize_witness([*items, annex])
    return dict(program_hex=code.hex(), control_block_hex=tx.control_block.hex(),
                script_pubkey_hex=tx.context.input_scriptpubkey.hex(),
                sighash_hex=tx.context.digest(code, 0xffffffff).hex(),
                witness_sha256=sha256(wire).hexdigest(),
                measurements=dict(signature_bytes=len(signature), program_bytes=len(code),
                                  natural_witness_bytes=natural, witness_bytes=len(wire),
                                  work=result.budget_spent, dispatches=result.decoded_positions,
                                  hash_calls=result.hash_calls, compression_blocks=result.hash_compression_blocks))


def make_vector():
    master = bytes(range(32))
    key, seed = keys(master)
    commitment = public_key(key, seed)
    code = program(commitment)
    arguments = pack_stream(seed + bytes(SIGNATURE_BYTES))
    control = _transaction(code, None).control_block
    annex = funding_annex([*arguments, code, control], register_witness_for_work(VERIFICATION_WORK))
    tx = _transaction(code, annex)
    signature = sign(key, seed, tx.context.digest(code, 0xffffffff))
    record = dict(test_master_hex=master.hex(), public_seed_hex=seed.hex(), commitment_hex=commitment.hex(),
                  signature_hex=signature.hex(), annex_bytes=len(annex))
    return {**record, **replay(record)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true", help="regenerate the public deterministic vector")
    options = parser.parse_args()
    if options.generate:
        print(json.dumps(make_vector(), indent=2))
    else:
        vector = load_vector(VECTOR)
        checked = replay(vector)
        if any(vector[field] != value for field, value in checked.items()):
            raise ValueError("recorded spend differs from Register Script execution")
        print(json.dumps(checked["measurements"], indent=2))
