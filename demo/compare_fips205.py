"""Measure signed FIPS spends using a common key and compiler."""

from bisect import bisect_left
import json

from compact_fips205 import compile_verifier, initial_stack
import compact_fips205_hints as hints
from compact_fips205_scalar import (
    inline_chains, inline_chains_raw, inline_path, inline_path_hints, path_stack, path_stack_hints,
)
from fips205_adapter import generate_keypair, sign
from fips205_reference import trace_verify
from fips205_spend import LEAF_VERSION, make_p2mr_transaction, verify_p2mr_commitment
from inline_repeat import compact_size
from scalar_chain import one_chain_at_a_time
from script_vm import DEMO_OPCODES, OPCODE_NAMES, VECTORIZE, decode_script, execute_compressed, witness_size


def funding_annex(items, target):
    """Smallest annex (including its 0x50 marker) funding target witness bytes."""
    natural = witness_size(items)
    if natural >= target:
        return None
    extra_count = len(compact_size(len(items) + 1)) - len(compact_size(len(items)))
    missing = target - natural - extra_count
    length = 1 + bisect_left(range(1, missing + 1), missing,
                             key=lambda n: n + len(compact_size(n)))
    return b"\x50" + bytes(length - 1)


def _spend(private_key, public_key, script, annex, arguments, leaf_version):
    tx = make_p2mr_transaction(script, annex, leaf_version=leaf_version)
    assert verify_p2mr_commitment(script, tx.control_block, tx.output_program, expected_leaf_version=leaf_version)
    message = tx.context.digest(script, 0xffffffff)
    trace = trace_verify(public_key, message, sign(private_key, message))
    assert trace.valid
    args = arguments(trace, public_key)
    result = execute_compressed(script, args, tx.control_block, annex=annex,
                                sighash_context=tx.context)
    assert result.stack == (b"\x01",) and not result.success_by_op_success
    return result, trace, [*args, script, tx.control_block]


def measure_variant(private_key, public_key, compiled, arguments, per_round, *, leaf_version=LEAF_VERSION):
    """Sign a probe to isolate fixed work, then sign with the inferred maximum funding."""
    script = compiled.encoded_script
    expanded_size = len(compiled.expanded_script)
    # A signed, generously funded transaction gives the exact fixed
    # work charge. Only the WOTS round count changes across signatures.
    probe = b"\x50" + bytes(max(expanded_size, 40000))
    result, trace, items = _spend(private_key, public_key, script, probe, arguments, leaf_version)
    max_work = result.budget_spent + (3570 - trace.wots_rounds) * per_round
    structure = max(expanded_size - len(script), result.decoded_positions)
    annex = funding_annex(items, max(structure, max_work - 50))
    result, trace, items = _spend(private_key, public_key, script, annex, arguments, leaf_version)
    assert result.budget_spent + (3570 - trace.wots_rounds) * per_round == max_work
    instructions = decode_script(compiled.expanded_script, leaf_version=leaf_version)
    opcodes = {ins.opcode for ins in instructions}
    primitives = {op for op in ("BITSLICE", "SHA256V_CHAIN", "SHA256V_CHAINS", "SHA256V_PATH")
                  if DEMO_OPCODES[op] in opcodes}
    primitives.update(f"VECTORIZE({OPCODE_NAMES[ins.immediate]})" for ins in instructions
                      if ins.opcode == VECTORIZE)
    return {
        "primitives": sorted(primitives),
        "encoded_bytes": len(script),
        "expanded_bytes": expanded_size,
        "decoded_positions": result.decoded_positions,
        "structural_witness_floor": structure,
        "natural_witness_bytes": witness_size(items),
        "annex_bytes": len(annex or b""),
        "witness_bytes": witness_size(items + ([annex] if annex else [])),
        "work": result.budget_spent,
        "work_upper_bound": max_work,
        "wots_rounds": trace.wots_rounds,
        "cleanstack": result.stack == (b"\x01",),
    }


def compare_variants(private_key, public_key):
    reports = {}
    # Round charges depend on the number of prefix segments and on
    # whether Script extracts the step counter for each executed hash.
    for name, compiler, arguments, path, chains, per_round in (
        ("baseline_only", hints.compile_verifier, path_stack_hints, inline_path_hints,
         inline_chains_raw, 4),
        ("indexed", compile_verifier, initial_stack, None, None, 3),
        ("indexed_hints", hints.compile_verifier, hints.initial_stack, None, None, 3),
        ("chains_only", hints.compile_verifier, path_stack_hints, inline_path_hints, None, 3),
        ("scalar_chain_only", hints.compile_verifier, path_stack_hints, inline_path_hints,
         one_chain_at_a_time, 4),
        ("scalar_chain_path", hints.compile_verifier, hints.initial_stack, None,
         one_chain_at_a_time, 4),
        ("scalar_chain_path_bitslice", compile_verifier, initial_stack, None,
         one_chain_at_a_time, 4),
        ("inline_paths", compile_verifier, path_stack, inline_path, None, 3),
        ("inline_chains", compile_verifier, initial_stack, None, inline_chains, 8),
        ("inline_both", compile_verifier, path_stack, inline_path, inline_chains, 8),
    ):
        compiled = compiler(public_key, path_body=path, chain_body=chains)
        reports[name] = measure_variant(private_key, public_key, compiled, arguments, per_round)
    return reports


if __name__ == "__main__":
    print(json.dumps(compare_variants(*generate_keypair()), indent=2))
