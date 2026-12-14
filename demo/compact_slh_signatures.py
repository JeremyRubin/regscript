"""Abbreviate an ordinary SHA2-128s signature using a certified subtree directory."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from hashlib import sha256
import hmac
import json
from secrets import token_bytes

from compact_fips205 import key_fields
from fips205_adapter import generate_keypair, randomizer_key, sign, verify
from fips205_reference import (
    SIGNATURE_BYTES, _address, _base_2b, trace_standard, trace_verify,
)
from fips205_spend import make_p2mr_transaction
from fixtures import load_vector
from indexed_hash import chain, merkle_path
from register_fips205 import LITERAL, Reg, byte, emit, stack_program, static_repeat
from register_vm import Op, STACK_LEAF_VERSION, execute_register, hash_widths
from script_vm import serialize_witness, witness_size
from witness_stream import pack_stream


HEIGHT = 9
ENTRIES = 1 << HEIGHT
CERT_BYTES = (35 + HEIGHT) * 16
BODY_BYTES = SIGNATURE_BYTES - CERT_BYTES
COMPACT_BYTES = BODY_BYTES + HEIGHT * 32
SETUP_CONTEXT = b"Bitcoin/P2MR/SLH-directory/v1"
SETUP_MESSAGE = b"\x00"
SETUP_LIMIT = 65536
FIXED_WORK = 3473
LOWER_LAYERS = 6
MAX_WORK = FIXED_WORK + LOWER_LAYERS * 510 + LOWER_LAYERS * 35


def directory_leaf(index, child_root):
    if len(child_root) != 16 or not 0 <= index < ENTRIES:
        raise ValueError("invalid directory entry")
    return sha256(b"\x00" + index.to_bytes(4, "big") + child_root).digest()


def directory_tree(roots):
    if len(roots) != ENTRIES:
        raise ValueError("directory requires all 512 subtrees")
    levels = [tuple(directory_leaf(i, root) for i, root in enumerate(roots))]
    for h in range(1, HEIGHT + 1):
        children = levels[-1]
        levels.append(tuple(
            sha256(b"\x01" + h.to_bytes(4, "big") + (i // 2).to_bytes(4, "big")
                   + children[i] + children[i + 1]).digest()
            for i in range(0, len(children), 2)
        ))
    return tuple(levels)


def top_record(trace):
    # The 32 unchecksummed WOTS digits encode the input root of layer 6.
    digits = trace.wots_digits[6][:32]
    child = bytes((a << 4) | b for a, b in zip(digits[::2], digits[1::2]))
    return int.from_bytes(trace.keypair_addresses[6], "big"), child


def valid_certificate(pk, index, child, suffix):
    """Verify exactly one layer-6 FIPS XMSS signature against the standard PK."""
    if len(pk) != 32 or len(child) != 16 or len(suffix) != CERT_BYTES or not 0 <= index < ENTRIES:
        return False
    seedpad = pk[:16] + bytes(48)
    digits = _base_2b(child, 4, 32)
    checksum = sum(15 - d for d in digits)
    digits += _base_2b((checksum << 4).to_bytes(2, "big"), 4, 3)
    ends = []
    for i, digit in enumerate(digits):
        prefix = seedpad + _address(6, 0, 0, index, i, 0)[:-4]
        state = suffix[16 * i:16 * (i + 1)]
        ends.append(chain((prefix,), state, digit, 15, 4, 16).values[0])
    leaf = sha256(seedpad + _address(6, 0, 1, index) + b"".join(ends)).digest()[:16]
    path = tuple(suffix[i:i + 16] for i in range(35 * 16, CERT_BYTES, 16))
    result = merkle_path((seedpad + _address(6, 0, 2)[:-8],), index, leaf, path, 4, 16)
    return result.values[0] == pk[16:]


@dataclass(frozen=True)
class Directory:
    public_key: bytes
    records: tuple
    levels: tuple

    @classmethod
    def checked(cls, public_key, records):
        records = tuple(records)
        if len(records) != ENTRIES or any(
            not valid_certificate(public_key, i, root, suffix)
            for i, (root, suffix) in enumerate(records)
        ):
            raise ValueError("invalid or incomplete FIPS certificate directory")
        return cls(public_key, records, directory_tree([root for root, _ in records]))

    @classmethod
    def enroll(cls, private, public_key):
        """Reference black-box setup using ordinary hedged signing on a separate context."""
        records = [None] * ENTRIES
        missing = ENTRIES
        for _ in range(SETUP_LIMIT):
            signature = sign(private, SETUP_MESSAGE, context=SETUP_CONTEXT)
            trace = trace_standard(public_key, SETUP_MESSAGE, signature, context=SETUP_CONTEXT)
            if not trace.valid:
                raise ValueError("invalid enrollment signature")
            index, root = top_record(trace)
            if records[index] is None:
                records[index] = (root, signature[-CERT_BYTES:])
                missing -= 1
                if missing == 0:
                    return cls.checked(public_key, records)
        raise ValueError("directory enrollment limit reached")

    @classmethod
    def enroll_screened(cls, private, public_key):
        """Select one hedged signing randomizer per top index before signing."""
        prf = randomizer_key(private, public_key)
        message = bytes((0, len(SETUP_CONTEXT))) + SETUP_CONTEXT + SETUP_MESSAGE
        selected = {}
        for _ in range(SETUP_LIMIT):
            entropy = token_bytes(16)
            r = hmac.digest(prf, entropy + message, "sha256")[:16]
            inner = sha256(r + public_key + message).digest()
            digest = sha256(r + public_key[:16] + inner + bytes(4)).digest()
            # The top XMSS leaf uses bits 45..53 of the 54-bit tree index.
            index = (int.from_bytes(digest[21:28], "big") >> 45) & 511
            selected.setdefault(index, entropy)
            if len(selected) == ENTRIES:
                break
        else:
            raise ValueError("directory screening limit reached")

        def certificate(index):
            signature = sign(private, SETUP_MESSAGE, context=SETUP_CONTEXT,
                             additional_randomness=selected[index])
            trace = trace_standard(public_key, SETUP_MESSAGE, signature, context=SETUP_CONTEXT)
            actual_index, child = top_record(trace)
            if not trace.valid or actual_index != index:
                raise ValueError("invalid screened enrollment signature")
            return child, signature[-CERT_BYTES:]

        with ThreadPoolExecutor(max_workers=4) as workers:
            return cls.checked(public_key, workers.map(certificate, range(ENTRIES)))

    @property
    def root(self):
        return self.levels[-1][0]

    def compress(self, message, signature):
        trace = trace_verify(self.public_key, message, signature)
        if not trace.valid:
            raise ValueError("invalid FIPS signature")
        index, root = top_record(trace)
        if self.records[index] != (root, signature[-CERT_BYTES:]):
            raise ValueError("top FIPS certificate differs from directory")
        proof = b"".join(level[(index >> h) ^ 1] for h, level in enumerate(self.levels[:-1]))
        return signature[:BODY_BYTES] + proof


def expand_signature(pk, message, directory_root, compact, certificate):
    """Verify and expand using the public archive entry for the selected subtree."""
    if len(compact) != COMPACT_BYTES or len(certificate) != CERT_BYTES:
        raise ValueError("invalid compact signature or certificate length")
    full = compact[:BODY_BYTES] + certificate
    trace = trace_verify(pk, message, full)
    if not trace.valid:
        raise ValueError("invalid expanded FIPS signature")
    index, root = top_record(trace)
    proof = tuple(compact[i:i + 32] for i in range(BODY_BYTES, COMPACT_BYTES, 32))
    computed = merkle_path((b"\x01",), index, directory_leaf(index, root), proof, 4, 32)
    if computed.values[0] != directory_root:
        raise ValueError("invalid subtree directory proof")
    return full


def program(pk, directory_root):
    """Apply the byte ranges specified in the BIP to the base 199-byte program."""
    if len(directory_root) != 32:
        raise ValueError("wrong directory root length")
    base = stack_program(pk, indexed_digits=False)
    r = Reg
    return b"".join((
        base[:49], base[54:117], static_repeat(LOWER_LAYERS, base[120:197]),
        emit(Op.HASH, r.NODE, 32, 3, byte(0), r.KEYPAIR, r.NODE),
        emit(Op.PATH, r.NODE, byte(1), r.KEYPAIR, HEIGHT, hash_widths(4, 32), r.NODE),
        emit(Op.VERIFY_EQUAL, r.NODE, LITERAL, 32), directory_root,
    ))


def execute_compact(pk, directory_root, compact, annex):
    code = program(pk, directory_root)
    tx = make_p2mr_transaction(code, annex, leaf_version=STACK_LEAF_VERSION)
    args = pack_stream(b"".join(key_fields(pk)) + compact)
    result = execute_register(code, args, tx.control_block, sighash_context=tx.context, annex=annex)
    return result, [*args, code, tx.control_block], tx.context.digest(code, 0xffffffff)


def sign_spend(private, directory):
    pk, root = directory.public_key, directory.root
    code = program(pk, root)
    tx = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION)
    message = tx.context.digest(code, 0xffffffff)
    raw = sign(private, message)
    compact = directory.compress(message, raw)
    trace = trace_verify(pk, message, raw)
    index, _ = top_record(trace)
    cert = directory.records[index][1]
    if expand_signature(pk, message, root, compact, cert) != raw or not verify(pk, message, raw):
        raise ValueError("FIPS expansion mismatch")
    result, items, _ = execute_compact(pk, root, compact, None)
    rounds, active = trace.wots_chain_counts(LOWER_LAYERS)
    fixed = result.budget_spent - rounds - active
    if fixed != FIXED_WORK:
        raise ValueError("compact spend work differs from the funding tariff")
    witness = serialize_witness(items)
    return {
        "public_key_hex": pk.hex(), "directory_root_hex": root.hex(),
        "program_hex": code.hex(), "annex_bytes": 0, "sighash_hex": message.hex(),
        "compact_signature_hex": compact.hex(), "top_certificate_hex": cert.hex(),
        "subtree_index": index, "rounds": rounds, "active_chains": active, "fixed_work": fixed,
        "work": result.budget_spent, "max_work": MAX_WORK, "dispatches": result.decoded_positions,
        "natural_witness_bytes": witness_size(items), "witness_bytes": len(witness),
        "witness_sha256": sha256(witness).hexdigest(),
    }


def replay(vector):
    pk = bytes.fromhex(vector["public_key_hex"])
    compact = bytes.fromhex(vector["compact_signature_hex"])
    root = bytes.fromhex(vector["directory_root_hex"])
    if program(pk, root).hex() != vector["program_hex"]:
        raise ValueError("program mismatch")
    length = vector["annex_bytes"]
    annex = b"\x50" + bytes(length - 1) if length else None
    result, items, message = execute_compact(pk, root, compact, annex)
    cert = bytes.fromhex(vector["top_certificate_hex"])
    expanded = expand_signature(pk, message, root, compact, cert)
    trace = trace_verify(pk, message, expanded)
    index, child = top_record(trace)
    rounds, active = trace.wots_chain_counts(LOWER_LAYERS)
    witness = serialize_witness(items + ([annex] if annex is not None else []))
    expected = {
        "subtree_index": index, "rounds": rounds, "active_chains": active,
        "work": result.budget_spent, "max_work": MAX_WORK,
        "fixed_work": result.budget_spent - rounds - active, "dispatches": result.decoded_positions,
        "natural_witness_bytes": witness_size(items), "witness_bytes": len(witness),
        "witness_sha256": sha256(witness).hexdigest(), "sighash_hex": message.hex(),
    }
    if any(vector[k] != v for k, v in expected.items()):
        raise ValueError("signed compact vector mismatch")
    if not valid_certificate(pk, index, child, cert):
        raise ValueError("invalid signed directory record")
    return {"program_bytes": len(program(pk, root)), "signature_bytes": len(compact),
            "expanded_signature_bytes": len(expanded), **expected}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sign", action="store_true", help="enroll all 512 subtrees, then sign a fresh spend")
    if parser.parse_args().sign:
        private, public_key = generate_keypair()
        fixture = sign_spend(private, Directory.enroll(private, public_key))
    else:
        fixture = load_vector("compact_slh_spend.json")
    print(json.dumps(replay(fixture), indent=2))
