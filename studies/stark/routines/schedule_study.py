"""Compare Stwo routine schedules under the 4h and byte-grammar transports."""
from argparse import ArgumentParser
from contextlib import closing
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

STUDY = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(STUDY))
from ladder.measure import load_reference
from ladder.parse import build_parser, encode
from ladder.wire import decode
from routines.build import build_routines
from routines.replay import build_encoder, encode_program


def check_mutations(vm, profile, chunks, program, proof):
    from replay import ROOTS, altered_streams
    from routines.reference import evaluate
    from script_vm import ScriptFailure
    from transport_replay import check_spend, transport_spend
    from witness_stream import WitnessStreamError

    annex = b"\x50" + bytes(131_071)
    funded = transport_spend(program, annex)
    if not check_spend(vm, funded, program, proof)[0]:
        raise ValueError("funded control rejected the original proof")

    def reject(label, candidate, invalid, control_tx):
        passed, attempts, opened, _, _ = check_spend(vm, control_tx, candidate, invalid)
        if passed or attempts != [len(candidate)] or opened != candidate:
            raise ValueError(f"invalid native control: {label}")
        # The reference reports the cause. The native API clears counters on failure.
        try:
            evaluate(candidate, invalid)
        except (ScriptFailure, WitnessStreamError) as failure:
            expected = {"truncated stream": "witness stream exhausted",
                        "surplus stream byte": "unconsumed witness stream bytes"}
            if str(failure) != expected.get(label, "register policy verification failed"):
                raise ValueError(f"unexpected failure for {label}") from failure
        else:
            raise ValueError(f"reference accepted {label}")
        return label

    rejected = [reject(label, program, invalid, funded) for label, invalid in altered_streams(profile, chunks)]
    for label, root in zip(("hybrid", "final"), ROOTS, strict=True):
        if root not in program:
            raise ValueError(f"missing {label} circuit commitment")
        changed = program.replace(root, bytes([root[0] ^ 1]) + root[1:])
        rejected.append(reject(label + " circuit commitment", changed, proof, transport_spend(changed, annex)))
    return rejected


def compare(vm, upstream, out, workspace, reference_decoder, diagnostic):
    from fips205_spend import verify_p2mr_commitment
    import register_vm
    from replay import upstream_fixture
    from routines import compiler, outline, reference
    from routines.predictors import specialize
    from script_vm import serialize_witness
    from transport_replay import check_spend, replay_presentations, transport_spend

    profile, chunks, _ = upstream_fixture(upstream)
    proof = b"".join(chunks)
    scalar = compiler.compile_program(profile)
    grouped = outline.compile_program(profile)
    encoder = build_parser(workspace)
    grammar_encoder = build_encoder(workspace)
    programs = {"scalar": scalar, "four_extra": specialize(scalar, threshold=32, limit=4),
                "split_scalar": specialize(scalar), "outlined": grouped,
                "split_outlined": specialize(grouped, threshold=16)}
    report = {}
    baseline_trace = None
    for name, program in programs.items():
        stream = encode(program, encoder)
        recovered = reference_decoder(stream)
        if recovered != program or decode(stream) != program:
            raise ValueError(f"{name}: 4h changed the program")
        item = b"\x04" + stream  # Study-only outer selector.
        tx = transport_spend(program)

        def opens(candidate):
            return verify_p2mr_commitment(candidate, tx.control_block, tx.output_program,
                                          expected_leaf_version=register_vm.STACK_LEAF_VERSION)

        if opens(item) or not opens(recovered):
            raise ValueError(f"{name}: unexpected TapLeaf commitment")
        witness = serialize_witness([proof, item, tx.control_block])
        capacity = min(4_000_000, 16 * len(witness))
        if len(program) > capacity:
            raise ValueError(f"{name}: decoded program exceeds expansion limit")

        trace = []

        def hash_segment(message):
            trace.append(message)
            return sha256(message)

        with patch.object(register_vm, "sha256", hash_segment):
            row = reference.evaluate(recovered, proof)
        if baseline_trace is None:
            baseline_trace = trace
        if trace != baseline_trace or len(trace) != 9_491:
            raise ValueError(f"{name}: verifier hash inputs changed")

        folder = out / name
        grammar = encode_program(recovered, grammar_encoder, workspace)
        presentations = replay_presentations(vm, tx, recovered, grammar, proof, folder)
        native = presentations["raw"]["regscript"]
        budget = register_vm.register_work_budget(len(witness))
        if (row["work"] != native["budget_spent"] or native["budget_spent"] > budget
                or row["peak_result_arena_bytes"] > capacity
                or row["body_dispatches"] != native["decoded_positions"]):
            raise ValueError(f"{name}: native proof or budget check failed")
        (folder / "program.bin").write_bytes(program)
        (folder / "program.4h").write_bytes(stream)
        (folder / "4h-spend.hex").write_text(tx.serialize(witness).hex() + "\n")
        row.update(stream_bytes=len(stream), item_bytes=len(item), stream_sha256=sha256(stream).hexdigest(),
                   proof_bytes=len(proof), transaction_weight=3 * len(tx.serialize()) + len(tx.serialize(witness)),
                   grammar_item_bytes=len(grammar), grammar_weight=presentations["encoded"]["transaction_weight"],
                   work_budget=budget, rejected=check_mutations(vm, profile, chunks, program, proof))
        report[name] = row

    if diagnostic:
        checked = json.loads(diagnostic.read_bytes())
        if (checked["hint_layout"] != profile["hint_layout"] or checked["diagnostic_checks"] != 31_605
                or [bytes.fromhex(item) for item in checked["witness"]] != chunks):
            raise ValueError("diagnostic profile differs from the original proof")
        program = specialize(outline.compile_program(checked), threshold=16)
        tx = transport_spend(program, b"\x50" + bytes(131_071))
        passed, _, opened, result, _ = check_spend(vm, tx, program, proof)
        if not passed or opened != program or (result.hash_calls, result.hash_compression_blocks) != (9491, 16278):
            raise ValueError("native diagnostic compilation failed")
        report["diagnostic"] = {"assertions": checked["diagnostic_checks"], "program_bytes": len(program),
                                "program_sha256": sha256(program).hexdigest(), "work": result.budget_spent}
    (out / "results.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--reference-decoder", type=Path, required=True, help="published s4h_header.py")
    parser.add_argument("--diagnostic", type=Path, help="upstream differential-reference JSON")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="stwo-schedules-") as directory:
        workspace = Path(directory)
        library = build_routines(STUDY, workspace)
        sys.path[:0] = list(map(str, (workspace / "demo", workspace / "interpreter", STUDY.parents[1] / "demo")))
        from conformance import Differential
        with closing(Differential(library, use_openssl=False, native_curve=False)) as vm:
            compare(vm, args.upstream, args.out, workspace,
                    load_reference(args.reference_decoder), args.diagnostic)
