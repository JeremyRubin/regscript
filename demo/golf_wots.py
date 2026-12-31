"""Sign and replay Winternitz spends with omitted zero challenge digits."""

import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
from math import comb
from pathlib import Path
from secrets import token_bytes
import subprocess
from threading import Lock

from fips205_spend import make_p2mr_transaction
from fixtures import load_vector
from register_fips205 import BYTE_UNITS, INDEX_BY_ITERATION, ITERATION, LITERAL, emit, static_repeat
from register_vm import STACK_DEST, STACK_LEAF_VERSION, Op, execute_register, hash_widths, stack_items
from script_vm import serialize_witness
from witness_stream import pack_stream


N = 16
END = 15


@dataclass(frozen=True)
class Profile:
    lanes: int
    digit_sum: int
    separate_tail: bool


EXPLICIT_TAIL = Profile(29, 295, True)
FULL_SUM_28 = Profile(28, 288, False)
FULL_SUM_27 = Profile(27, 276, False)


def mean_signing_trials(profile):
    """Uniform 128-bit candidates divided by the number of signable digit strings."""
    lanes = profile.lanes
    rounds = END * lanes - profile.digit_sum
    # Count compositions of the residual rounds with each lane capped at 15.
    count = sum((-1)**j * comb(lanes, j) * comb(rounds - 16*j + lanes - 1, lanes - 1)
                for j in range(rounds // 16 + 1))
    return 2**128 / count


def _digits(profile, digest, randomizer, *, signing=False):
    challenge = sha256(digest + randomizer).digest()[:N]
    # Reject most signing candidates before unpacking all 32 digits.
    tail_bits = 4 * (32 - profile.lanes)
    tail = int.from_bytes(challenge[profile.lanes // 2:], "big") & ((1 << tail_bits) - 1)
    if (signing or profile.separate_tail) and tail:
        return None
    digits = [d for byte in challenge for d in (byte >> 4, byte & 15)]
    return digits[:profile.lanes] if sum(digits) == profile.digit_sum else None


def _advance(seed, lane, state, start, stop):
    prefix = seed + bytes([lane])
    for step in range(start, stop):
        state = sha256(prefix + bytes([step]) + state).digest()[:N]
    return state


def _commit(profile, seed, endpoints):
    tail = bytes(2) if profile.separate_tail else b""
    return sha256(seed + profile.digit_sum.to_bytes(2, "big") + tail + b"".join(endpoints)).digest()


def _find_randomizer(profile, digest, helper):
    if helper is not None:
        # Only the message and a fresh private search start leave the signer.
        result = subprocess.run([helper, str(profile.lanes)], input=digest + token_bytes(N),
                                stdout=subprocess.PIPE, check=True)
        candidate = result.stdout
        if len(candidate) != N:
            raise ValueError("nonce search returned an invalid candidate")
        digits = _digits(profile, digest, candidate, signing=True)
        if digits is None:
            raise ValueError("nonce search returned an invalid candidate")
        return candidate, digits
    while True:
        candidates = token_bytes(1024 * N)
        for offset in range(0, len(candidates), N):
            candidate = candidates[offset:offset + N]
            digits = _digits(profile, digest, candidate, signing=True)
            if digits is not None:
                return candidate, digits


class OneTimeKey:
    """A process-local reservation for one signature, including concurrent handles."""

    def __init__(self, profile=EXPLICIT_TAIL):
        self.profile = profile
        self.public_seed = token_bytes(N)
        self._secrets = [token_bytes(N) for _ in range(profile.lanes)]
        self._lock = Lock()
        self.commitment = _commit(profile, self.public_seed, [
            _advance(self.public_seed, i, x, 0, END) for i, x in enumerate(self._secrets)
        ])

    def sign_once(self, digest, *, nonce_search=None):
        if len(digest) != 32:
            raise ValueError("expected a 32-byte TapSighash")
        with self._lock:
            if not self._secrets:
                raise ValueError("one-time key already retired")
            secrets = tuple(self._secrets)
            self._secrets.clear()
        randomizer, digits = _find_randomizer(self.profile, digest, nonce_search)
        return randomizer + b"".join(_advance(self.public_seed, i, x, 0, d)
                                    for i, (x, d) in enumerate(zip(secrets, digits)))


def verify(seed, commitment, digest, signature, profile=EXPLICIT_TAIL):
    """Check the signature predicate. P2MR execution also enforces witness funding."""
    if (len(seed) != N or len(commitment) != 32 or len(digest) != 32
            or len(signature) != N * (1 + profile.lanes)):
        return False
    digits = _digits(profile, digest, signature[:N])
    if digits is None:
        return False
    return _commit(profile, seed, [
        _advance(seed, i, signature[(i+1)*N:(i+2)*N], d, END)
        for i, d in enumerate(digits)
    ]) == commitment


def program(commitment, profile=EXPLICIT_TAIL):
    if len(commitment) != 32:
        raise ValueError("expected a 32-byte key commitment")
    seed, nonce, sighash, digest, digits, total = range(6)
    digit, state = (7, 8) if profile.separate_tail else (6, 7)
    sum_digits = profile.lanes if profile.separate_tail else 32
    suffix_code = b""
    key_fields = [seed, total]
    if profile.separate_tail:
        tail = 6
        suffix_code = emit(Op.SLICE, tail, digest, 4 * profile.lanes, 12, 2)
        key_fields.append(tail)
    key_fields.append(stack_items(profile.lanes))
    return b"".join((
        emit(Op.READ, seed, N),
        emit(Op.READ, nonce, N),
        emit(Op.SIGHASH, sighash, 0),
        emit(Op.HASH, digest, N, 2, sighash, nonce),
        emit(Op.DIGITS, digits, digest, 0, 4, sum_digits),
        emit(Op.SUM_ABS, total, digits, 0, 2),
        suffix_code,
        static_repeat(profile.lanes,
            emit(Op.SLICE, digit, BYTE_UNITS | INDEX_BY_ITERATION | digits, 0, 1, 1),
            emit(Op.READ, state, N),
            emit(Op.CHAIN, STACK_DEST, state, digit, END, hash_widths(1, N), 2, seed, ITERATION)),
        emit(Op.HASH, state, 32, len(key_fields), *key_fields),
        emit(Op.VERIFY_EQUAL, state, LITERAL, 32) + commitment,
    ))


def packed_program(commitment, profile):
    import register_encoding as enc
    from register_policy import PolicyOp
    from register_vm import policy_op

    if len(commitment) != 32:
        raise ValueError("expected a 32-byte key commitment")
    seed, nonce, sighash, digest, digits, total = range(6)
    digit, state = (7, 8) if profile.separate_tail else (6, 7)
    sum_digits = profile.lanes if profile.separate_tail else 32
    suffix_code = b""
    key_fields = [seed, total]
    if profile.separate_tail:
        tail = 6
        suffix_code = enc.slice_value(tail, digest, 4 * profile.lanes, 12, 2)
        key_fields.append(tail)
    key_fields.append(stack_items(profile.lanes))
    return b"".join((
        emit(Op.READ, seed, N),
        emit(Op.READ, nonce, N),
        emit(Op.SIGHASH, sighash, 0),
        enc.hash_segments(digest, N, sighash, nonce),
        enc.digits(digits, digest, 0, 4, sum_digits),
        enc.reduce_bytes(enc.Reduction.L1, total, digits, 0, 2, broadcast=True),
        # The public-key commitment includes a big-endian digit sum.
        policy_op(PolicyOp.BYTEREV, total, total),
        suffix_code,
        static_repeat(profile.lanes,
            enc.slice_value(digit, digits, 0, 1, byte_units=True, indexed=True),
            emit(Op.READ, state, N),
            emit(Op.CHAIN, STACK_DEST, state, digit, END, hash_widths(1, N), 2, seed, ITERATION)),
        enc.hash_segments(state, 32, *key_fields),
        enc.verify_equal(state, commitment),
    ))


def _record(profile, seed, commitment, signature, sibling):
    code = program(commitment, profile)
    tx = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION, sibling_hash=sibling)
    digest = tx.context.digest(code, 0xffffffff)
    if not verify(seed, commitment, digest, signature, profile):
        raise ValueError("one-time signature failed native verification")
    args = pack_stream(seed + signature)
    witness = serialize_witness([*args, code, tx.control_block])
    vm = execute_register(code, args, tx.control_block, sighash_context=tx.context)
    return dict(public_seed_hex=seed.hex(), commitment_hex=commitment.hex(),
                signature_hex=signature.hex(), program_hex=code.hex(), sibling_hex=tx.control_block[1:].hex(),
                sighash_hex=digest.hex(), script_pubkey_hex=tx.context.input_scriptpubkey.hex(),
                witness_sha256=sha256(witness).hexdigest(), measurements=dict(
                    program_bytes=len(code), signature_bytes=len(signature),
                    witness_bytes=len(witness), work=vm.budget_spent, rounds=vm.hash_calls - 2,
                    dispatches=vm.decoded_positions, compression_blocks=vm.hash_compression_blocks))


def make_vector(sibling, profile=EXPLICIT_TAIL, *, nonce_search=None):
    key = OneTimeKey(profile)
    code = program(key.commitment, profile)
    tx = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION, sibling_hash=sibling)
    signature = key.sign_once(tx.context.digest(code, 0xffffffff), nonce_search=nonce_search)
    return _record(profile, key.public_seed, key.commitment, signature, sibling)


def replay(vector, profile=EXPLICIT_TAIL):
    fields = ("public_seed_hex", "commitment_hex", "signature_hex", "sibling_hex")
    result = _record(profile, *(bytes.fromhex(vector[key]) for key in fields))
    if result != vector:
        raise ValueError("golfed Winternitz spend differs from vector")
    return result["measurements"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sign", type=int, choices=(27, 28, 29),
                        help="generate a fresh one-time spend for the given number of chains")
    parser.add_argument("--nonce-search", type=Path, help="optional compiled wots_nonce_search helper")
    args = parser.parse_args()
    if args.nonce_search and args.sign is None:
        parser.error("--nonce-search requires --sign")
    for profile, filename in ((EXPLICIT_TAIL, "golf_wots_spend.json"),
                              (FULL_SUM_28, "golf_wots_28_spend.json"),
                              (FULL_SUM_27, "golf_wots_27_spend.json")):
        if args.sign is not None and args.sign != profile.lanes:
            continue
        vector = load_vector(filename)
        if args.sign is not None:
            helper = args.nonce_search.resolve() if args.nonce_search else None
            sibling = bytes.fromhex(vector["sibling_hex"])
            fresh = make_vector(sibling, profile, nonce_search=helper)
            print(json.dumps(fresh, indent=2))
        else:
            report = replay(vector, profile)
            print(f"{profile.lanes} chains, {mean_signing_trials(profile):,.0f} mean signing trials")
            print(json.dumps(report, indent=2))
