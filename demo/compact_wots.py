"""Constant-sum Winternitz P2MR spends using the scalar register toolkit."""

import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
from secrets import token_bytes
import subprocess
from threading import Lock

from fips205_spend import SIBLING_HASH, make_p2mr_transaction
from fixtures import load_vector
from register_deque import deque_program
from register_fips205 import BYTE_UNITS, INDEX_BY_ITERATION, ITERATION, LITERAL, byte, emit, static_repeat
from register_vm import (
    DEQUE_LEAF_VERSION, STACK_DEST, STACK_LEAF_VERSION, Op, execute_register,
    hash_widths, stack_items,
)
from script_vm import serialize_witness
from witness_stream import pack_stream


N = 16


@dataclass(frozen=True)
class Parameters:
    digit_bits: int
    lanes: int
    target: int
    fixed_work: int


# Domain selector, digit encoding, fixed sum, and VM work before chain rounds.
P2MR_PROFILE = 0x0D
PROFILES = {
    4: Parameters(4, 32, 240, 393),
    5: Parameters(5, 26, 500, 329),
    8: Parameters(8, 16, 2040, 208),
    12: Parameters(4, 32, 335, 393),
    P2MR_PROFILE: Parameters(5, 26, 543, 329),
    14: Parameters(6, 22, 1141, 288),
}


def _parameters(profile):
    if profile not in PROFILES:
        raise ValueError("unknown compact Winternitz profile")
    return PROFILES[profile]


def target_sum(profile):
    return _parameters(profile).target


def verification_rounds(profile):
    p = _parameters(profile)
    return p.lanes * ((1 << p.digit_bits) - 1) - p.target


def signature_bytes(profile):
    return N * (1 + _parameters(profile).lanes)


def _digits(profile, public_seed, nonce, sighash):
    p = _parameters(profile)
    digest = sha256(bytes([2, profile]) + public_seed + nonce + sighash).digest()
    if p.digit_bits == 8:
        return digest[:p.lanes]
    # The total digit width can end partway through the final digest byte.
    value = int.from_bytes(digest, "big") >> (256 - p.lanes * p.digit_bits)
    mask = (1 << p.digit_bits) - 1
    return bytes((value >> (i * p.digit_bits)) & mask for i in reversed(range(p.lanes)))


def _advance(profile, public_seed, lane, state, start, end):
    prefix = bytes([0, profile]) + public_seed + bytes([lane])
    for step in range(start, end):
        state = sha256(prefix + bytes([step]) + state).digest()[:N]
    return state


def _commit(profile, public_seed, endpoints):
    return sha256(bytes([1, profile]) + public_seed + b"".join(endpoints)).digest()


class CompactKey:
    """Single-process demo signer. All aliases share the one-time reservation."""

    def __init__(self, profile):
        p = _parameters(profile)
        lanes = p.lanes
        self.profile = profile
        self.public_seed = token_bytes(N)
        self._secrets = [token_bytes(N) for _ in range(lanes)]
        self._lock = Lock()
        self.commitment = _commit(profile, self.public_seed, [
            _advance(profile, self.public_seed, i, state, 0, (1 << p.digit_bits) - 1)
            for i, state in enumerate(self._secrets)
        ])

    def sign_once(self, digest, *, nonce_search=None):
        if len(digest) != 32:
            raise ValueError("expected a 32-byte TapSighash")
        with self._lock:
            if not self._secrets:
                raise ValueError("one-time key already retired")
            secrets = tuple(self._secrets)
            self._secrets.clear()
        target = target_sum(self.profile)
        if nonce_search is not None and self.profile == 14:
            result = subprocess.run([nonce_search, "compact-14"], input=self.public_seed + digest,
                                    stdout=subprocess.PIPE, check=True)
            nonce = result.stdout
            digits = _digits(self.profile, self.public_seed, nonce, digest)
            if len(nonce) != N or sum(digits) != target:
                raise ValueError("native randomizer search returned an invalid candidate")
        else:
            while True:
                nonce = token_bytes(N)
                digits = _digits(self.profile, self.public_seed, nonce, digest)
                if sum(digits) == target:
                    break
        return nonce + b"".join(
            _advance(self.profile, self.public_seed, i, state, 0, digit)
            for i, (state, digit) in enumerate(zip(secrets, digits))
        )


def verify(profile, public_seed, commitment, digest, signature):
    if (len(public_seed) != N or len(commitment) != 32 or len(digest) != 32
            or len(signature) != signature_bytes(profile)):
        return False
    digits = _digits(profile, public_seed, signature[:N], digest)
    if sum(digits) != target_sum(profile):
        return False
    p = _parameters(profile)
    endpoints = [
        _advance(profile, public_seed, i, signature[(i + 1)*N:(i + 2)*N], digit, (1 << p.digit_bits) - 1)
        for i, digit in enumerate(digits)
    ]
    return _commit(profile, public_seed, endpoints) == commitment


def program(profile, commitment):
    p = _parameters(profile)
    lanes = p.lanes
    if len(commitment) != 32:
        raise ValueError("expected a 32-byte public commitment")
    seed, nonce, sighash, digits, total, prefix, digit, state = range(8)
    hash_bytes = (p.digit_bits * lanes + 7) // 8
    split = emit(Op.DIGITS, digits, digits, 0, p.digit_bits, lanes) if p.digit_bits != 8 else b""
    return b"".join((
        emit(Op.READ, seed, N),
        emit(Op.READ, nonce, N),
        emit(Op.SIGHASH, sighash, 0),
        emit(Op.HASH, digits, hash_bytes, 5, byte(2), byte(profile), seed, nonce, sighash),
        split,
        emit(Op.SUM_ABS, total, digits, 0, 2),
        emit(Op.VERIFY_EQUAL, total, LITERAL, 2) + target_sum(profile).to_bytes(2, "big"),
        emit(Op.JOIN, prefix, 3, byte(0), byte(profile), seed),
        static_repeat(lanes,
            emit(Op.SLICE, digit, BYTE_UNITS | INDEX_BY_ITERATION | digits, 0, 1, 1),
            emit(Op.READ, state, N),
            emit(Op.CHAIN, STACK_DEST, state, digit, (1 << p.digit_bits) - 1, hash_widths(1, N),
                 2, prefix, ITERATION)),
        emit(Op.HASH, state, 32, 4, byte(1), byte(profile), seed, stack_items(lanes)),
        emit(Op.VERIFY_EQUAL, state, LITERAL, 32) + commitment,
    ))


def packed_program(profile, commitment):
    import register_encoding as enc

    p = _parameters(profile)
    lanes = p.lanes
    if len(commitment) != 32:
        raise ValueError("expected a 32-byte public commitment")
    seed, nonce, sighash, digits, total, prefix, digit, state = range(8)
    hash_bytes = (p.digit_bits * lanes + 7) // 8
    split = enc.digits(digits, digits, 0, p.digit_bits, lanes) if p.digit_bits != 8 else b""
    return b"".join((
        emit(Op.READ, seed, N),
        emit(Op.READ, nonce, N),
        emit(Op.SIGHASH, sighash, 0),
        enc.hash_segments(digits, hash_bytes, byte(2), byte(profile), seed, nonce, sighash),
        split,
        enc.reduce_bytes(enc.Reduction.L1, total, digits, 0, 2, broadcast=True),
        enc.verify_equal(total, target_sum(profile).to_bytes(2, "little")),
        emit(Op.JOIN, prefix, 3, byte(0), byte(profile), seed),
        static_repeat(lanes,
            enc.slice_value(digit, digits, 0, 1, byte_units=True, indexed=True),
            emit(Op.READ, state, N),
            emit(Op.CHAIN, STACK_DEST, state, digit, (1 << p.digit_bits) - 1, hash_widths(1, N),
                 2, prefix, ITERATION)),
        enc.hash_segments(state, 32, byte(1), byte(profile), seed, stack_items(lanes)),
        enc.verify_equal(state, commitment),
    ))


def deque_verifier(profile, commitment):
    """Each chain contributes one fixed-size endpoint to the commitment hash."""
    # The 16-lane radix-256 profile fits 695 CU for every accepted digit sum.
    return deque_program([(N, _parameters(profile).lanes)], packed_program(profile, commitment),
                         contribution=695 if profile == 8 else None)


def witness_stream(profile, public_seed, signature):
    if len(public_seed) != N or len(signature) != signature_bytes(profile):
        raise ValueError("invalid compact WOTS witness field length")
    return public_seed + signature


def required_work(profile, *, leaf_version=DEQUE_LEAF_VERSION):
    """Upper bound for all accepted digit distributions of this profile."""
    rounds = verification_rounds(profile)
    parameters = _parameters(profile)
    if leaf_version == STACK_LEAF_VERSION:
        return parameters.fixed_work + rounds
    size = len(deque_verifier(profile, bytes(32)))
    # Each lane revisits two segments for r-1 rounds: floor((r+2)/4).
    # Packed L1 has no per-digit charge. Include directory and entry ticks.
    fixed = parameters.fixed_work - parameters.lanes + 1 + (size + 7) // 8
    return fixed + rounds + (rounds + 2 * parameters.lanes) // 4


def funded_transaction(profile, commitment, sibling_hash):
    code = deque_verifier(profile, commitment)
    return make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=sibling_hash)


def _spend(profile, seed, commitment, signature, tx, code):
    digest = tx.context.digest(code, 0xffffffff)
    if not verify(profile, seed, commitment, digest, signature):
        raise ValueError("compact WOTS signature failed independent verification")
    annex = tx.context.annex
    args = pack_stream(witness_stream(profile, seed, signature))
    items = [*args, code, tx.control_block]
    natural = len(serialize_witness(items))
    if annex is not None:
        items.append(annex)
    witness = serialize_witness(items)
    vm = execute_register(code, args, tx.control_block, sighash_context=tx.context, annex=annex)
    return dict(
        profile=profile, public_seed_hex=seed.hex(), commitment_hex=commitment.hex(),
        sibling_hex=tx.control_block[1:].hex(), script_pubkey_hex=tx.context.input_scriptpubkey.hex(),
        annex_bytes=len(annex or b""), program_hex=code.hex(), signature_hex=signature.hex(),
        sighash_hex=digest.hex(), witness_sha256=sha256(witness).hexdigest(),
        measurements=dict(
            signature_bytes=len(signature), program_bytes=len(code), raw_witness_bytes=natural,
            annex_bytes=len(annex or b""), witness_bytes=len(witness), rounds=verification_rounds(profile),
            work=vm.budget_spent, dispatches=vm.decoded_positions,
            hash_calls=vm.hash_calls, compression_blocks=vm.hash_compression_blocks,
        ),
    )


def make_vector(profile, sibling_hash=SIBLING_HASH):
    key = CompactKey(profile)
    code = deque_verifier(profile, key.commitment)
    tx = funded_transaction(profile, key.commitment, sibling_hash)
    signature = key.sign_once(tx.context.digest(code, 0xffffffff))
    return _spend(profile, key.public_seed, key.commitment, signature, tx, code)


def replay(vector, *, leaf_version=DEQUE_LEAF_VERSION):
    profile = vector["profile"]
    commitment = bytes.fromhex(vector["commitment_hex"])
    size = vector["annex_bytes"]
    annex = b"\x50" + bytes(size - 1) if size else None
    code = (program if leaf_version == STACK_LEAF_VERSION else deque_verifier)(profile, commitment)
    tx = make_p2mr_transaction(code, annex, leaf_version=leaf_version,
                               sibling_hash=bytes.fromhex(vector["sibling_hex"]))
    actual = _spend(profile, bytes.fromhex(vector["public_seed_hex"]), commitment,
                    bytes.fromhex(vector["signature_hex"]), tx, code)
    if actual != vector:
        raise ValueError("compact WOTS spend differs from vector")
    return actual["measurements"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--study", action="store_true", help="also replay the study parameter sets")
    args = parser.parse_args()
    if args.study:
        vectors = load_vector("compact_wots_spends.json")
        result = {profile: replay(v, leaf_version=STACK_LEAF_VERSION) for profile, v in vectors.items()}
    else:
        result = replay(load_vector("compact_wots_deque_spend.json"))
    print(json.dumps(result, indent=2))
