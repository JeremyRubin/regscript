"""Replay the selected compact Script spend or the alternative register leaf."""

import argparse
from hashlib import sha256
import json

import compact_fips205_hints as compact
from fips205_reference import trace_verify
from fips205_spend import LEAF_VERSION, make_p2mr_transaction, verify_p2mr_commitment
from fixtures import load_vector
import register_fips205 as register
from register_vm import execute_register
from script_vm import execute_compressed, serialize_witness


def _signed_context(program, version, key, signature, expected_sighash):
    tx = make_p2mr_transaction(program, leaf_version=version)
    if not verify_p2mr_commitment(program, tx.control_block, tx.output_program,
                                  expected_leaf_version=version):
        raise ValueError("P2MR commitment check failed")
    message = tx.context.digest(program, 0xffffffff)
    if message.hex() != expected_sighash:
        raise ValueError("transaction sighash differs from signed vector")
    trace = trace_verify(key, message, signature)
    if not trace.valid:
        raise ValueError("independent FIPS signature verification failed")
    return tx, trace


def _witness_size(stack, program, control, expected_digest):
    witness = serialize_witness([*stack, program, control])
    if sha256(witness).hexdigest() != expected_digest:
        raise ValueError("serialized witness differs from signed vector")
    return len(witness)


def replay_compact(vector):
    key = bytes.fromhex(vector["public_key_hex"])
    compiled = compact.compile_verifier(key)
    program = compiled.encoded_script
    if sha256(program).hexdigest() != vector["encoded_script_sha256"]:
        raise ValueError("compiled Script differs from signed vector")
    tx, trace = _signed_context(program, LEAF_VERSION, key, bytes.fromhex(vector["signature_hex"]),
                                vector["sighash_hex"])
    stack = compact.initial_stack(trace, key)
    size = _witness_size(stack, program, tx.control_block, vector["witness_sha256"])
    result = execute_compressed(program, stack, tx.control_block, sighash_context=tx.context)
    if result.success_by_op_success or result.stack != (b"\x01",):
        raise ValueError("Script did not execute to a single true result")
    return {
        "program_bytes": len(program),
        "expanded_script_bytes": len(compiled.expanded_script),
        "witness_bytes": size,
        "witness_arguments": len(stack),
        "decoded_opcode_positions": result.decoded_positions,
        "peak_stack_items": result.peak_stack_elements,
        "illustrative_work_units": result.budget_spent,
        "fips_hash_calls": trace.hash_calls,
        "fips_sha256_compressions": trace.sha256_blocks,
        "wots_rounds": trace.wots_rounds,
    }


def replay_register(vector):
    key = bytes.fromhex(vector["public_key_hex"])
    program = register.program(key)
    if program.hex() != vector["program_hex"]:
        raise ValueError("register program differs from signed vector")
    signature = b"".join(map(bytes.fromhex, vector["signature_parts_hex"]))
    tx, trace = _signed_context(program, register.LEAF_VERSION, key, signature, vector["sighash_hex"])
    if tx.output_program.hex() != vector["output_program_hex"]:
        raise ValueError("P2MR output differs from signed vector")
    stack = register.initial_stack(signature, key)
    size = _witness_size(stack, program, tx.control_block, vector["witness_sha256_hex"])
    result = execute_register(program, stack, tx.control_block, research=True, sighash_context=tx.context)
    # The register program also hashes its committed key and context field.
    if result.hash_calls != trace.hash_calls + 1 or result.budget_remaining < 0:
        raise ValueError("register execution work differs from the signed trace")
    return {
        "program_bytes": len(program),
        "witness_bytes": size,
        "witness_arguments": len(stack),
        "executed_instructions": result.decoded_positions,
        "illustrative_work_units": result.budget_spent,
        "fips_hash_calls": trace.hash_calls,
        "fips_sha256_compressions": trace.sha256_blocks,
        "wots_rounds": trace.wots_rounds,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--register", action="store_true", help="replay the register-leaf alternative")
    if parser.parse_args().register:
        filename, replay = "studies/register_fips205_spend.json", replay_register
    else:
        filename, replay = "studies/compact_fips205_hints_spend.json", replay_compact
    vector = load_vector(filename)
    print(json.dumps({"verified_spend": filename, **replay(vector)}, indent=2))
