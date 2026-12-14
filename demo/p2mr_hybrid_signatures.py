"""Build and verify either of two independent hash-signature paths to one P2MR root."""

from hashlib import sha256
import json

import compact_wots as wots
from fips205_adapter import generate_keypair, sign, verify
from fips205_reference import trace_verify
from fips205_spend import make_p2mr_transaction
from fixtures import load_vector
from inline_repeat import compact_size
from register_fips205 import deque_verifier
from register_stream import witness_stream as fips_stream
from register_vm import DEQUE_LEAF_VERSION, execute_register
from script_vm import serialize_witness, tagged_hash
from witness_stream import pack_stream


def tapleaf(program, *, leaf_version=DEQUE_LEAF_VERSION):
    return tagged_hash(b"TapLeaf", bytes([leaf_version]) + compact_size(len(program)) + program)


def branch_transaction(program, sibling_program, annex):
    return make_p2mr_transaction(program, annex, leaf_version=DEQUE_LEAF_VERSION,
                                 sibling_hash=tapleaf(sibling_program))


def _annex(size):
    return b"\x50" + bytes(size - 1) if size else None


def _spend(tx, code, stream, signature):
    args = pack_stream(stream)
    annex = tx.context.annex
    items = [*args, code, tx.control_block]
    if annex is not None:
        items.append(annex)
    serialized = serialize_witness(items)
    vm = execute_register(code, args, tx.control_block, sighash_context=tx.context, annex=annex)
    return {
        "annex_bytes": len(annex or b""),
        "control_block_hex": tx.control_block.hex(),
        "sighash_hex": tx.context.digest(code, 0xffffffff).hex(),
        "signature_hex": signature.hex(),
        "witness_sha256": sha256(serialized).hexdigest(),
        "witness_bytes": len(serialized),
        "work": vm.budget_spent,
    }


def make_vector():
    private, public_key = generate_keypair()
    one_time = wots.CompactKey(wots.P2MR_PROFILE)
    f = deque_verifier(public_key)
    w = wots.deque_verifier(wots.P2MR_PROFILE, one_time.commitment)
    tx_w = branch_transaction(w, f, None)
    tx_f = branch_transaction(f, w, None)
    sig_w = one_time.sign_once(tx_w.context.digest(w, 0xffffffff))
    fips_digest = tx_f.context.digest(f, 0xffffffff)
    sig_f = sign(private, fips_digest)
    if not verify(public_key, fips_digest, sig_f):
        raise ValueError("OpenSSL did not verify the FIPS signature")
    vector = {
        "script_pubkey_hex": tx_w.context.input_scriptpubkey.hex(),
        "fips_public_key_hex": public_key.hex(),
        "wots_public_seed_hex": one_time.public_seed.hex(),
        "wots_commitment_hex": one_time.commitment.hex(),
        "one_time": _spend(tx_w, w, wots.witness_stream(wots.P2MR_PROFILE, one_time.public_seed, sig_w), sig_w),
        "stateless": _spend(tx_f, f, fips_stream(public_key, sig_f), sig_f),
    }
    replay(vector)
    return vector


def replay(vector):
    public_key = bytes.fromhex(vector["fips_public_key_hex"])
    public_seed = bytes.fromhex(vector["wots_public_seed_hex"])
    commitment = bytes.fromhex(vector["wots_commitment_hex"])
    f = deque_verifier(public_key)
    w = wots.deque_verifier(wots.P2MR_PROFILE, commitment)
    report = {}
    for name, code, sibling in (("one_time", w, f), ("stateless", f, w)):
        record = vector[name]
        signature = bytes.fromhex(record["signature_hex"])
        tx = branch_transaction(code, sibling, _annex(record["annex_bytes"]))
        if tx.context.input_scriptpubkey.hex() != vector["script_pubkey_hex"]:
            raise ValueError("branch does not open the recorded P2MR output")
        digest = tx.context.digest(code, 0xffffffff)
        if name == "one_time":
            valid = wots.verify(wots.P2MR_PROFILE, public_seed, commitment, digest, signature)
            stream = wots.witness_stream(wots.P2MR_PROFILE, public_seed, signature)
        else:
            valid = trace_verify(public_key, digest, signature).valid
            stream = fips_stream(public_key, signature)
        if not valid:
            raise ValueError(f"independent signature verification failed for {name}")
        if _spend(tx, code, stream, signature) != record:
            raise ValueError(f"spend differs from public vector for {name}")
        report[name] = {
            "program_bytes": len(code),
            "signature_bytes": len(signature),
            "annex_bytes": record["annex_bytes"],
            "witness_bytes": record["witness_bytes"],
            "work": record["work"],
        }
    return report


if __name__ == "__main__":
    saved = load_vector("p2mr_hybrid_deque_spend.json")
    print(json.dumps(replay(saved), indent=2))
