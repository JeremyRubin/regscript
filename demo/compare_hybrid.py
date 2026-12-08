"""Replay full SHA2-128s spends, or sign new ones funded for every valid chain count."""

import argparse
from dataclasses import dataclass
from functools import partial
from hashlib import sha256
import json
from typing import Callable

import compact_fips205_hints as selected
from compare_fips205 import funding_annex
from fips205_adapter import generate_keypair, sign, verify
from fips205_reference import trace_verify
from fips205_spend import LEAF_VERSION, make_p2mr_transaction, verify_p2mr_commitment
from fixtures import load_vector
import hybrid_locals
import hybrid_stream
from script_vm import (LOCALS_LEAF, LOCALS_STREAM_LEAF, SPLIT_STREAM_LEAF, STREAM_LEAF,
                       execute_compressed, serialize_witness, witness_size)


@dataclass(frozen=True)
class Profile:
    version: int
    compiler: Callable
    arguments: Callable


PROFILES = {
    "baseline": Profile(LEAF_VERSION, selected.compile_verifier, selected.initial_stack),
    "locals": Profile(LOCALS_LEAF, hybrid_locals.compile_verifier, selected.initial_stack),
    "stream": Profile(STREAM_LEAF, hybrid_stream.compile_verifier, hybrid_stream.witness_chunks),
    "combined": Profile(LOCALS_STREAM_LEAF, partial(hybrid_stream.compile_verifier, locals=True),
                        hybrid_stream.witness_chunks),
    "split": Profile(SPLIT_STREAM_LEAF, hybrid_stream.compile_split_verifier,
                     hybrid_stream.split_arguments),
}


def _measure(profile, key, compiled, tx, signature):
    script = compiled.encoded_script
    message = tx.context.digest(script, 0xffffffff)
    if not verify_p2mr_commitment(script, tx.control_block, tx.output_program,
                                  expected_leaf_version=profile.version):
        raise ValueError("P2MR commitment failed")
    trace = trace_verify(key, message, signature)
    if not trace.valid:
        raise ValueError("invalid FIPS signature")
    args = profile.arguments(trace, key)
    annex = tx.context.annex
    result = execute_compressed(script, args, tx.control_block, annex=annex, sighash_context=tx.context)
    if result.success_by_op_success or result.stack != (b"\x01",):
        raise ValueError("verifier did not execute to cleanstack")
    natural_items = [*args, script, tx.control_block]
    witness = serialize_witness(natural_items + ([annex] if annex else []))
    # All branches with variable WOTS work are internal to the same indexed
    # hash instruction. Other op counts, operand widths and tariffs are fixed.
    fixed = result.budget_spent - 3 * trace.wots_rounds
    upper_bound = fixed + 3 * 3570
    floor = max(upper_bound - 50, len(compiled.expanded_script) - len(script),
                result.decoded_positions)
    cover = funding_annex(natural_items, floor)
    return {
        "program_bytes": len(script), "expanded_bytes": len(compiled.expanded_script),
        "natural_witness_bytes": witness_size(natural_items), "witness_bytes": len(witness),
        "decoded_positions": result.decoded_positions, "peak_live_items": result.peak_stack_elements,
        "wots_rounds": trace.wots_rounds, "work_units": result.budget_spent,
        "fixed_work_units": fixed, "max_work_units": upper_bound,
        "worst_funded_witness_bytes": witness_size(natural_items + ([cover] if cover else [])),
    }, natural_items, sha256(witness).hexdigest()


def replay(name, public_key, spend):
    profile = PROFILES[name]
    compiled = profile.compiler(public_key)
    script = compiled.encoded_script
    length = spend["annex_bytes"]
    annex = (b"\x50" + bytes(length - 1)) if length else None
    tx = make_p2mr_transaction(script, annex, leaf_version=profile.version)
    if (sha256(script).hexdigest() != spend["encoded_script_sha256"]
            or tx.context.digest(script, 0xffffffff).hex() != spend["sighash_hex"]):
        raise ValueError("leaf or message differs from the recorded spend")
    measurements, _, digest = _measure(profile, public_key, compiled, tx,
                                       bytes.fromhex(spend["signature_hex"]))
    if digest != spend["witness_sha256"]:
        raise ValueError("serialized witness differs from the recorded spend")
    return measurements


def sign_spend(name, private, key, annex=None):
    profile = PROFILES[name]
    compiled = profile.compiler(key)
    script = compiled.encoded_script
    tx = make_p2mr_transaction(script, annex, leaf_version=profile.version)
    message = tx.context.digest(script, 0xffffffff)
    signature = sign(private, message)
    if not verify(key, message, signature):
        raise ValueError("OpenSSL signature verification failed")
    measurements, natural_items, digest = _measure(profile, key, compiled, tx, signature)
    return {
        "signature_hex": signature.hex(), "annex_bytes": len(annex or b""),
        "encoded_script_sha256": sha256(script).hexdigest(),
        "witness_sha256": digest, "sighash_hex": message.hex(), "measurements": measurements,
    }, natural_items


def sign_funded():
    private, key = generate_keypair()
    reports = {}
    for name in PROFILES:
        probe, items = sign_spend(name, private, key, b"\x50" + bytes(16383))
        target = probe["measurements"]["worst_funded_witness_bytes"]
        spend, _ = sign_spend(name, private, key, funding_annex(items, target))
        if spend["measurements"]["witness_bytes"] != target:
            raise ValueError("funded witness failed to reproduce the target")
        reports[name] = spend["measurements"]
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sign-funded", action="store_true", help="sign fresh worst-funded spends in OpenSSL")
    if parser.parse_args().sign_funded:
        reports = sign_funded()
    else:
        vector = load_vector("studies/hybrid_fips205_spends.json")
        key = bytes.fromhex(vector["public_key_hex"])
        reports = {name: replay(name, key, vector["spends"][name]) for name in PROFILES}
    print(json.dumps(reports, indent=2))
