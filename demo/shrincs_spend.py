"""Replay or regenerate the two signed SHRINCS P2MR spends."""

import argparse
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import sys

from fips205_spend import make_p2mr_transaction
from fixtures import load_vector
from p2mr_hybrid_signatures import tapleaf
from register_vm import STACK_LEAF_VERSION, execute_register
from script_vm import serialize_witness
from shrincs_gsr import stateful_program, stateless_program
from witness_stream import pack_stream


def branches(public_key):
    """Both paths spend the same prevout and pay back to its scriptPubKey."""
    stateful = stateful_program(public_key)
    stateless = stateless_program(public_key)
    for name, code, sibling in (("stateful", stateful, stateless), ("stateless", stateless, stateful)):
        tx = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION,
                                   sibling_hash=tapleaf(sibling, leaf_version=STACK_LEAF_VERSION),
                                   output_scriptpubkey=None)
        yield name, code, tx


def signed_case(code, tx, signature):
    args = pack_stream(signature)
    witness = serialize_witness([*args, code, tx.control_block])
    result = execute_register(code, args, tx.control_block, sighash_context=tx.context)
    return {
        "program_hex": code.hex(),
        "control_block_hex": tx.control_block.hex(),
        "sighash_hex": tx.context.digest(code, 0xffffffff).hex(),
        "signature_hex": signature.hex(),
        "witness_sha256": sha256(witness).hexdigest(),
        "witness_bytes": len(witness),
        "transaction_weight": 3 * len(tx.serialize()) + len(tx.serialize(witness)),
        "work": result.budget_spent,
    }


def replay(vector):
    report = {}
    for name, code, tx in branches(bytes.fromhex(vector["public_key_hex"])):
        if (tx.context.input_amount != vector["spent_amount_sat"]
                or tx.context.input_scriptpubkey.hex() != vector["script_pubkey_hex"]
                or tx.serialize().hex() != vector["unsigned_transaction_hex"]):
            raise ValueError(f"transaction differs from the {name} vector")
        expected = vector[name]
        signature = bytes.fromhex(expected["signature_hex"])
        if signed_case(code, tx, signature) != expected:
            raise ValueError(f"spend differs from the {name} vector")
        report[name] = {
            "program_bytes": len(code),
            "signature_bytes": len(signature),
            "witness_bytes": expected["witness_bytes"],
            "transaction_weight": expected["transaction_weight"],
            "work": expected["work"],
        }
    return report


def generate(reference):
    seed = (sha256(b"SHRINCS GSR secret key").digest()
            + sha256(b"SHRINCS GSR seed 2").digest()[:16])
    keypair = reference.shrincs_keygen(seed, bytes([1, 8]))
    if isinstance(keypair, reference.Err):
        raise ValueError("SHRINCS reference key generation failed")
    secret, public = keypair
    vector = {"public_key_hex": public.hex(), "spent_amount_sat": 100000}
    for name, code, tx in branches(public):
        vector.setdefault("script_pubkey_hex", tx.context.input_scriptpubkey.hex())
        vector.setdefault("unsigned_transaction_hex", tx.serialize().hex())
        if tx.context.input_scriptpubkey.hex() != vector["script_pubkey_hex"]:
            raise ValueError("SHRINCS leaves do not share one P2MR output")
        message = tx.context.digest(code, 0xffffffff)
        position = 143 if name == "stateful" else None
        signature = reference.shrincs_sign(message, b"bitcoin-tx", secret, position, bytes(16))
        if isinstance(signature, reference.Err) or not reference.shrincs_verify(
                message, signature, b"bitcoin-tx", public):
            raise ValueError(f"SHRINCS reference rejected the {name} signature")
        vector[name] = signed_case(code, tx, signature)
    return vector


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", type=Path, help="SHRINCS BIP reference shrincs.py")
    args = parser.parse_args()
    if args.reference is None:
        print(json.dumps(replay(load_vector("shrincs_spend.json")), indent=2))
    else:
        spec = importlib.util.spec_from_file_location("shrincs_reference", args.reference)
        if spec is None or spec.loader is None:
            raise ValueError("cannot load SHRINCS reference")
        reference = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = reference
        spec.loader.exec_module(reference)
        print(json.dumps(generate(reference), indent=2))
