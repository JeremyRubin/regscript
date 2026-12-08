"""Stateless FORS and constant-sum WOTS executed by the existing Register Script."""

import argparse
from hashlib import sha256
import hmac
import json

from fips205_spend import SIBLING_HASH, make_p2mr_transaction
from fixtures import load_vector
from register_fips205 import BYTE_UNITS, INDEX_BY_ITERATION, ITERATION, LITERAL, NEXT_ITEM
from register_fips205 import byte, emit, static_repeat
from register_vm import STACK_DEST, STACK_LEAF_VERSION, Op, execute_register, hash_widths, stack_items
from script_vm import serialize_witness
from witness_stream import pack_stream


N = 16
FORS_TREES = 10
FORS_HEIGHT = 13
LAYERS = 4
HEIGHT = 10
CHAINS = 22
DIGIT_BITS = 6
END = (1 << DIGIT_BITS) - 1
TARGET = 1064
COUNTER_BYTES = 4
BOTTOM_BYTES = N + FORS_TREES * (FORS_HEIGHT + 1) * N
LAYER_BYTES = COUNTER_BYTES + (CHAINS + HEIGHT) * N
SIGNATURE_BYTES = BOTTOM_BYTES + LAYERS * LAYER_BYTES
VECTOR = "yukon_portable_spend.json"


def _be(value, width):
    return value.to_bytes(width, "big")


def _h(data):
    return sha256(data).digest()[:N]


def _prf(key, data):
    return hmac.digest(key, data, "sha256")[:N]


def _address(seed, layer, tree):
    return seed + bytes([layer]) + _be(tree, 8)


def _advance(prefix, state, end):
    for step in range(end):
        state = _h(prefix + bytes([step]) + state)
    return state


def _tree(nodes, index, base, prefix, width):
    """Fold a complete subtree. The base indexes its first leaf in the forest."""
    siblings = []
    while len(nodes) > 1:
        siblings.append(nodes[index ^ 1])
        index >>= 1
        base >>= 1
        level = prefix + _be(len(siblings), width)
        nodes = [_h(level + _be(base + i // 2, width) + nodes[i] + nodes[i + 1])
                 for i in range(0, len(nodes), 2)]
    return nodes[0], siblings


def _wots_secrets(key, address):
    return [_prf(key, b"\x09" + address + bytes([i])) for i in range(CHAINS)]


def _wots_leaf(key, address):
    states = _wots_secrets(key, address)
    endpoints = [_advance(b"\x04" + address + bytes([i]), state, END)
                 for i, state in enumerate(states)]
    return _h(b"\x05" + address + b"".join(endpoints))


def _xmss(key, seed, layer, tree, leaf):
    address = _address(seed, layer, tree)
    leaves = [_wots_leaf(key, address + _be(i, 2)) for i in range(1 << HEIGHT)]
    return _tree(leaves, leaf, 0, b"\x06" + address, 2)


def public_key(key, seed):
    """Derive the committed key before selecting a transaction or message."""
    if len(key) != 32 or len(seed) != N:
        raise ValueError("expected 32 secret key bytes and a 16-byte public seed")
    root, _ = _xmss(key, seed, LAYERS - 1, 0, 0)
    return sha256(b"\x07" + seed + root).digest()


def _fors(key, seed, position, digest):
    prefix = b"\x01" + seed + _be(position, 8)
    roots = []
    proof = []
    size = 1 << FORS_HEIGHT
    for tree in range(FORS_TREES):
        shift = 256 - FORS_HEIGHT * (tree + 1)
        leaf = (int.from_bytes(digest, "big") >> shift) & (size - 1)
        base = tree * size
        secrets = [_prf(key, b"\x08" + seed + _be(position, 8) + _be(base + i, 3))
                   for i in range(size)]
        leaves = [_h(prefix + bytes(3) + _be(base + i, 3) + secret)
                  for i, secret in enumerate(secrets)]
        root, path = _tree(leaves, leaf, base, prefix, 3)
        proof.extend([secrets[leaf], *path])
        roots.append(root)
    return _h(b"\x02" + seed + _be(position, 8) + b"".join(roots)), proof


def _wots_open(key, address, child):
    base = sha256(b"\x03" + address + child)
    # Summing six bit planes avoids constructing 22 digits on every rejected trial.
    lanes = sum(1 << (DIGIT_BITS * i) for i in range(CHAINS))
    b0, b1, b2, b3, b4, b5 = (lanes << i for i in range(DIGIT_BITS))
    for ctr in range(1 << (8 * COUNTER_BYTES)):
        counter = _be(ctr, COUNTER_BYTES)
        ctx = base.copy()
        ctx.update(counter)
        v = int.from_bytes(ctx.digest()[:17], "big") >> 4
        total = ((v & b0).bit_count() + 2 * (v & b1).bit_count()
                 + 4 * (v & b2).bit_count() + 8 * (v & b3).bit_count()
                 + 16 * (v & b4).bit_count() + 32 * (v & b5).bit_count())
        if total == TARGET:
            digits = [(v >> (DIGIT_BITS * i)) & END for i in reversed(range(CHAINS))]
            states = _wots_secrets(key, address)
            signature = [_advance(b"\x04" + address + bytes([i]), state, digit)
                         for i, (state, digit) in enumerate(zip(states, digits))]
            return [counter, *signature]
    raise ValueError("constant-sum counter search exhausted")


def sign(key, seed, message):
    if len(key) != 32 or len(seed) != N or len(message) != 32:
        raise ValueError("invalid key, public seed or message length")
    salt = _prf(key, b"\x0a" + seed + message)
    digest = sha256(b"\x00" + seed + salt + message).digest()
    position = int.from_bytes(digest[17:22], "big")
    child, bottom = _fors(key, seed, position, digest)
    return salt + b"".join(bottom) + sign_hypertree(key, seed, position, child)


def sign_hypertree(key, seed, position, child):
    """Caller must supply the unique, independently constructed bottom root at this address.

    Each bottom-tree algorithm needs dedicated key material. Allowing callers to select
    an arbitrary child at a previously signed address would reuse a Winternitz key.
    """
    if len(key) != 32 or len(seed) != N or len(child) != N or not 0 <= position < 1 << (HEIGHT * LAYERS):
        raise ValueError("invalid hypertree key, leaf address or bottom root")
    signature = []
    for layer in range(LAYERS):
        position, leaf = divmod(position, 1 << HEIGHT)
        address = _address(seed, layer, position) + _be(leaf, 2)
        signature.extend(_wots_open(key, address, child))
        child, path = _xmss(key, seed, layer, position, leaf)
        signature.extend(path)
    return b"".join(signature)


def fors_program():
    """Consume the FORS openings and write root r7 using seed r0, digest r3 and position r4."""
    seed, digest, pos, prefix, index, child = 0, 3, 4, 5, 6, 7
    loop = static_repeat(FORS_TREES,
        emit(Op.SLICE, index, INDEX_BY_ITERATION | digest, 0, FORS_HEIGHT, 2),
        emit(Op.JOIN_BITS, index, ITERATION, index, FORS_HEIGHT, 3),
        emit(Op.PATH, STACK_DEST, prefix, index, 128 + FORS_HEIGHT, hash_widths(3, N), NEXT_ITEM))
    return b"".join((emit(Op.JOIN, prefix, 3, byte(1), seed, pos), loop,
                     emit(Op.HASH, child, N, 4, byte(2), seed, pos, stack_items(FORS_TREES))))


def hypertree_program(commitment):
    """Authenticate the child root r7 at the position r4 under seed r0."""
    if len(commitment) != 32:
        raise ValueError("expected a 32-byte public key commitment")
    seed, pos, prefix, child, leaf, address, challenge, state, value = 0, 4, 5, 7, 8, 9, 10, 11, 12
    chains = static_repeat(CHAINS,
        emit(Op.SLICE, value, BYTE_UNITS | INDEX_BY_ITERATION | challenge, 0, 1, 1),
        emit(Op.READ, state, N),
        emit(Op.CHAIN, STACK_DEST, state, value, END, hash_widths(1, N), 3, byte(4), address, ITERATION))
    layers = static_repeat(LAYERS,
        emit(Op.SLICE, leaf, pos, 64 - HEIGHT, HEIGHT, 2),
        emit(Op.SLICE, pos, pos, 0, 64 - HEIGHT, 8),
        emit(Op.JOIN, prefix, 3, seed, ITERATION, pos),
        emit(Op.JOIN, address, 2, prefix, leaf),
        emit(Op.READ, value, COUNTER_BYTES),
        emit(Op.HASH, challenge, 17, 4, byte(3), address, child, value),
        emit(Op.DIGITS, challenge, challenge, 0, DIGIT_BITS, CHAINS),
        emit(Op.SUM_ABS, value, challenge, 0, 2),
        emit(Op.VERIFY_EQUAL, value, LITERAL, 2) + _be(TARGET, 2),
        chains,
        emit(Op.HASH, child, N, 3, byte(5), address, stack_items(CHAINS)),
        emit(Op.JOIN, prefix, 2, byte(6), prefix),
        emit(Op.PATH, child, prefix, leaf, HEIGHT, hash_widths(2, N), child))
    return b"".join((layers,
        emit(Op.HASH, child, 32, 3, byte(7), seed, child),
        emit(Op.VERIFY_EQUAL, child, LITERAL, 32) + commitment))


def program(commitment):
    seed, salt, message, digest, pos = range(5)
    return b"".join((
        emit(Op.READ, seed, N),
        emit(Op.READ, salt, N),
        emit(Op.SIGHASH, message, 0),
        emit(Op.HASH, digest, 32, 4, byte(0), seed, salt, message),
        emit(Op.SLICE, pos, BYTE_UNITS | digest, 17, 5, 8),
        fors_program(), hypertree_program(commitment),
    ))


def replay(record):
    commitment = bytes.fromhex(record["commitment_hex"])
    code = program(commitment)
    tx = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION, sibling_hash=SIBLING_HASH)
    message = tx.context.digest(code, 0xffffffff)
    seed = bytes.fromhex(record["public_seed_hex"])
    signature = bytes.fromhex(record["signature_hex"])
    if len(seed) != N or len(signature) != SIGNATURE_BYTES:
        raise ValueError("invalid public seed or signature length")
    arguments = pack_stream(seed + signature)
    vm = execute_register(code, arguments, tx.control_block, sighash_context=tx.context)
    wire = serialize_witness([*arguments, code, tx.control_block])
    return dict(program_hex=code.hex(), sighash_hex=message.hex(),
                control_block_hex=tx.control_block.hex(), script_pubkey_hex=tx.context.input_scriptpubkey.hex(),
                witness_sha256=sha256(wire).hexdigest(),
                measurements=dict(signature_bytes=len(signature), program_bytes=len(code),
                                  witness_bytes=len(wire), stream_bytes=len(seed) + len(signature), consumed_work=vm.budget_spent,
                                  remaining_work=vm.budget_remaining, dispatches=vm.decoded_positions,
                                  hash_calls=vm.hash_calls, compression_blocks=vm.hash_compression_blocks))


def make_vector():
    key = bytes(range(32))
    seed = bytes(range(240, 256))
    commitment = public_key(key, seed)
    code = program(commitment)
    tx = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION, sibling_hash=SIBLING_HASH)
    message = tx.context.digest(code, 0xffffffff)
    record = dict(test_secret_hex=key.hex(), public_seed_hex=seed.hex(),
                  commitment_hex=commitment.hex(), signature_hex=sign(key, seed, message).hex())
    return {**record, **replay(record)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true", help="regenerate the deterministic public test vector")
    if parser.parse_args().generate:
        print(json.dumps(make_vector(), indent=2))
    else:
        stored = load_vector(VECTOR)
        result = replay(stored)
        if any(stored[field] != value for field, value in result.items()):
            raise ValueError("serialized P2MR witness differs from the test vector")
        print(json.dumps(result["measurements"], indent=2))
