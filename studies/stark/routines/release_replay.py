"""Replay the fixed-word routine compiler through the public native and Python VMs."""
from argparse import ArgumentParser
from contextlib import closing
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

STUDY = Path(__file__).resolve().parents[1]
ROOT = STUDY.parents[1]
sys.path[:0] = list(map(str, (STUDY, ROOT / "demo", ROOT / "interpreter")))
import conformance
from conformance import Differential
from fips205_spend import make_p2mr_transaction, verify_p2mr_commitment
from ladder.measure import load_reference
from ladder.parse import build_parser, encode
from ladder.wire import decode
import register_vm
from replay import ROOTS, altered_streams, upstream_fixture
from routines.outline import compile_program
from routines.predictors import specialize
from routines.reference import evaluate
from script_vm import ScriptFailure, serialize_witness
from transport_replay import check_spend

# Every original verifier SHA-256 preimage in order, prefixed by its uint32
# little-endian length. Measured independently on the e93dc658 compiler.
TRANSCRIPT = "3fc62c1f540cf3eb3681e7c3943ab8adc905e2fb1fc8c4f9a0f179328a96af44"


def build(profile):
    return specialize(compile_program(profile), threshold=16)


def spend(program, annex=None):
    return make_p2mr_transaction(program, annex, leaf_version=register_vm.ROUTINE_LEAF_VERSION,
                                 sibling_hash=None, output_scriptpubkey=None)


def check_invalid(vm, profile, program, chunks, make_spend=spend):
    proof = b"".join(chunks)
    annex = b"\x50" + bytes(131_071)
    funded = make_spend(program, annex)
    if not check_spend(vm, funded, program, proof)[0]:
        raise ValueError("funded control rejected the original proof")

    def reject(label, candidate, witness, tx):
        valid, attempts, authenticated, _, _ = check_spend(vm, tx, candidate, witness)
        if valid or attempts != [len(candidate)] or authenticated != candidate:
            raise ValueError(f"native invalid-proof check failed for {label}")
        try:
            register_vm.execute_register(candidate, [witness], tx.control_block, sighash_context=tx.context, annex=annex)
        except ScriptFailure as failure:
            expected = {"truncated stream": "witness stream exhausted",
                        "surplus stream byte": "unconsumed witness stream bytes"}
            reason = "register policy verification failed"
            if tx.control_block[0] & 0xfe == register_vm.DEQUE_LEAF_VERSION:
                # Packed range checks use VERIFY. Transcript comparisons use VERIFY_EQUAL.
                reason = "verification failed" if label.startswith("field word ") else "register equality failed"
            if str(failure) != expected.get(label, reason):
                raise ValueError(f"unexpected reference rejection for {label}: {failure}") from failure
        else:
            raise ValueError(f"reference accepted {label}")
        return label

    rejected = [reject(label, program, invalid, funded) for label, invalid in altered_streams(profile, chunks)]
    for label, root in zip(("hybrid circuit commitment", "final circuit commitment"), ROOTS, strict=True):
        if root not in program:
            raise ValueError(f"missing {label}")
        changed = program.replace(root, bytes([root[0] ^ 1]) + root[1:])
        rejected.append(reject(label, changed, proof, make_spend(changed, annex)))
    return rejected


def check_transcript(vm, program, proof, tx, *, compute_ticks=None, physical_program_bytes=None):
    python_transcript, native_transcript = sha256(), sha256()

    def record(transcript, message):
        transcript.update(len(message).to_bytes(4, "little"))
        transcript.update(message)

    def record_python(message):
        record(python_transcript, message)
        return sha256(message)

    native_digest = conformance.python_digest

    def record_native(user, kind, parts, count, output):
        if kind != 0:
            raise ValueError("unexpected hash algorithm in the Stwo verifier")
        record(native_transcript, b"".join(parts[i].bytes() for i in range(count)))
        return native_digest(user, kind, parts, count, output)

    with patch.object(register_vm, "sha256", record_python), patch.object(conformance, "python_digest", record_native):
        raw = vm.execute(program, [proof], tx.control_block, sighash_context=tx.context,
                         compute_ticks=compute_ticks, physical_program_bytes=physical_program_bytes)
    if ((python_transcript.hexdigest(), native_transcript.hexdigest()) != (TRANSCRIPT, TRANSCRIPT)
            or (raw.hash_calls, raw.hash_compression_blocks) != (9491, 16278)):
        raise ValueError("Stwo hash transcript differs from the original verifier")
    return raw


def replay(vm, upstream, out, reference_decoder, diagnostic):
    profile, chunks, _ = upstream_fixture(upstream)
    proof = b"".join(chunks)
    program = build(profile)
    tx = spend(program)
    raw = check_transcript(vm, program, proof, tx)
    counters = evaluate(program, proof)
    if counters["body_dispatches"] != raw.decoded_positions or counters["work"] != raw.budget_spent:
        raise ValueError("routine schedule instrumentation disagrees with release execution")

    with TemporaryDirectory() as path:
        stream = encode(program, build_parser(Path(path)))
    decoded = reference_decoder(stream)
    if decoded != program or decode(stream) != program:
        raise ValueError("external 4h decoders differ from the compiled program")

    # A P2MR transport can authenticate this decoded program and supply it
    # to the release VM. The serialized 4h witness determines its own limits.
    item = b"\x04" + stream
    if verify_p2mr_commitment(item, tx.control_block, tx.output_program,
                              expected_leaf_version=register_vm.ROUTINE_LEAF_VERSION):
        raise ValueError("external item unexpectedly opened the decoded commitment")
    tx.context.authenticate_leaf(decoded, tx.control_block)
    raw_witness = serialize_witness([proof, program, tx.control_block])
    wire_witness = serialize_witness([proof, item, tx.control_block])
    wire_budget = register_vm.register_work_budget(len(wire_witness))
    wire_capacity = min(4_000_000, 16 * len(wire_witness))
    if raw.budget_spent > wire_budget or max(len(program), counters["peak_result_arena_bytes"]) > wire_capacity:
        raise ValueError("external transport would exceed its resource budget")
    raw_tx, wire_tx = tx.serialize(raw_witness), tx.serialize(wire_witness)
    base_weight = 3 * len(tx.serialize())
    report = {**counters, "proof_bytes": len(proof), "proof_sha256": sha256(proof).hexdigest(),
              "transcript_sha256": TRANSCRIPT, "raw_weight": base_weight + len(raw_tx),
              "raw_budget": raw.budget_spent + raw.budget_remaining, "stream_bytes": len(stream),
              "stream_sha256": sha256(stream).hexdigest(), "item_bytes": len(item),
              "external_weight": base_weight + len(wire_tx), "external_budget": wire_budget,
              "rejected": check_invalid(vm, profile, program, chunks)}
    if diagnostic:
        trace = json.loads(diagnostic.read_bytes())
        if (trace["diagnostic_checks"] != 31_605 or trace["hint_layout"] != profile["hint_layout"]
                or [bytes.fromhex(page) for page in trace["witness"]] != chunks):
            raise ValueError("diagnostic fixture differs from the original proof")
        checked = build(trace)
        diag_tx = spend(checked)
        result = vm.execute(checked, [proof], diag_tx.control_block, sighash_context=diag_tx.context)
        if (result.hash_calls, result.hash_compression_blocks) != (9491, 16278):
            raise ValueError("diagnostic verifier hash counts changed")
        report["diagnostic"] = {"assertions": trace["diagnostic_checks"], "program_bytes": len(checked),
                                "program_sha256": sha256(checked).hexdigest(), "work": result.budget_spent}
    out.mkdir(parents=True, exist_ok=True)
    (out / "program.bin").write_bytes(program)
    (out / "program.4h").write_bytes(stream)
    (out / "spend.hex").write_text(raw_tx.hex() + "\n")
    (out / "4h-spend.hex").write_text(wire_tx.hex() + "\n")
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--library", type=Path, default=ROOT / "interpreter/build/libregister.so")
    parser.add_argument("--reference-decoder", type=Path, required=True, help="published s4h_header.py")
    parser.add_argument("--diagnostic", type=Path, help="upstream differential-reference JSON")
    args = parser.parse_args()
    with closing(Differential(args.library, use_openssl=False, native_curve=False)) as vm:
        result = replay(vm, args.upstream, args.out, load_reference(args.reference_decoder), args.diagnostic)
    print(json.dumps(result, indent=2))
