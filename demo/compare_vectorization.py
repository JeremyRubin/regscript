"""Replay a mapped WOTS+ verifier or compare scalar and mapped Scripts on a fresh key."""

import argparse
from hashlib import sha256
import json

import compact_fips205_hints as selected
from fixtures import load_vector
import hybrid_stream
from compare_fips205 import measure_variant
from fips205_adapter import generate_keypair
from fips205_spend import LEAF_VERSION
from inline_repeat import Literal
from replay_fips205 import _signed_context, _witness_size
from scalar_chain import one_chain_at_a_time
from script_vm import (DEMO_OPCODES, PAGE_PRICED_STACK_LEAF, VECTORIZE, VECTOR_LEAF,
                       decode_script, execute_compressed)


def vectorized_wots(k):
    return (35, 15, 4, 16, k, Literal(bytes([VECTORIZE, DEMO_OPCODES["SHA256V_CHAIN"]])))


def replay(vector):
    key = bytes.fromhex(vector["public_key_hex"])
    compiled = selected.compile_verifier(key, chain_body=vectorized_wots)
    script = compiled.encoded_script
    if sha256(script).hexdigest() != vector["encoded_script_sha256"]:
        raise ValueError("mapped Script does not match the recorded leaf")
    tx, trace = _signed_context(script, VECTOR_LEAF, key, bytes.fromhex(vector["signature_hex"]),
                                vector["sighash_hex"])
    args = selected.initial_stack(trace, key)
    witness = _witness_size(args, script, tx.control_block, vector["witness_sha256"])
    result = execute_compressed(script, args, tx.control_block, sighash_context=tx.context)
    if result.success_by_op_success or result.stack != (b"\x01",):
        raise ValueError("mapped verifier did not execute to cleanstack")
    instructions = decode_script(compiled.expanded_script, leaf_version=VECTOR_LEAF)
    if any(ins.opcode == DEMO_OPCODES["SHA256V_CHAINS"] for ins in instructions):
        raise ValueError("mapped verifier used the dedicated batch operation")
    return {
        "encoded_bytes": len(script), "expanded_bytes": len(compiled.expanded_script),
        "decoded_positions": result.decoded_positions, "witness_bytes": witness,
        "vector_maps": sum(ins.opcode == VECTORIZE for ins in instructions),
        "work": result.budget_spent, "wots_rounds": trace.wots_rounds,
    }


def compare():
    from scalar_lane_layouts import address_hint_stack, checked_address_chain, literal_lanes

    private, key = generate_keypair()
    configs = (
        ("batch", None, selected.initial_stack, 3, LEAF_VERSION),
        ("repeated_scalar", one_chain_at_a_time, selected.initial_stack, 4, LEAF_VERSION),
        ("scalar_literal_lanes", literal_lanes, selected.initial_stack, 3, LEAF_VERSION),
        ("scalar_checked_prefix", checked_address_chain, address_hint_stack, 3, LEAF_VERSION),
        ("vectorized_scalar", vectorized_wots, selected.initial_stack, 3, VECTOR_LEAF),
    )
    reports = {}
    for name, body, stack, per_round, version in configs:
        compiled = selected.compile_verifier(key, chain_body=body)
        reports[name] = measure_variant(private, key, compiled, stack, per_round, leaf_version=version)
    reports["page_priced_stack"] = measure_variant(
        private, key, hybrid_stream.compile_verifier(key), hybrid_stream.witness_chunks,
        3, leaf_version=PAGE_PRICED_STACK_LEAF,
    )
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sign", action="store_true", help="sign all matched, worst-funded spends in OpenSSL")
    if parser.parse_args().sign:
        report = compare()
    else:
        vector = load_vector("studies/vector_stack_spend.json")
        report = replay(vector)
    print(json.dumps(report, indent=2))
