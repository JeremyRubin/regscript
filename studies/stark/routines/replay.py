"""Recompile the pinned STWO verifier and verify both presentations of its routines."""
from argparse import ArgumentParser
from contextlib import closing
from hashlib import sha256
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory

STUDY = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(STUDY))


def build_encoder(workspace):
    encoder = workspace / "grammar_encode"
    subprocess.run([*shlex.split(os.environ.get("CXX", "c++")), "-O2", "-std=c++17",
                    str(STUDY / "transport/grammar_encode.cpp"),
                    *shlex.split(os.environ.get("LDFLAGS", "")), "-o", str(encoder)], check=True)
    return encoder


def encode_program(program, encoder, workspace):
    source = workspace / "source.bin"
    item = workspace / "wire.bin"
    source.write_bytes(program)
    subprocess.run([str(encoder), str(source), str(item)], check=True)
    return item.read_bytes()


def replay(vm, upstream, encoder, workspace, out, diagnostic):
    from compare_fips205 import funding_annex
    from register_vm import register_witness_for_work
    from routines.compiler import compile_program
    from replay import ROOTS, altered_streams, upstream_fixture
    from transport_replay import check_spend, replay_presentations, transport_spend

    profile, chunks, _ = upstream_fixture(upstream)
    proof = b"".join(chunks)
    program = compile_program(profile)
    encoded = encode_program(program, encoder, workspace)
    tx = transport_spend(program)
    valid, _, _, raw_result, _ = check_spend(vm, tx, program, proof)
    if not valid:
        raise ValueError("raw presentation rejected the pinned proof")
    annex = funding_annex([proof, encoded, tx.control_block],
                          register_witness_for_work(raw_result.budget_spent))
    if annex is not None:
        if check_spend(vm, transport_spend(program, annex[:-1] or None), encoded, proof)[0]:
            raise ValueError("shorter annex already funds the compressed spend")
        tx = transport_spend(program, annex)
    reports = replay_presentations(vm, tx, program, encoded, proof, out)

    rejected = []
    def reject(label, wire, stream, transaction, committed=None):
        valid, attempts, candidate, _, _ = check_spend(vm, transaction, wire, stream)
        if valid:
            raise ValueError(f"accepted {label}")
        if committed is not None and (attempts != [len(wire), len(committed)] or candidate != committed):
            raise ValueError(f"{label} stopped before reaching its committed program")
        rejected.append(label)

    # Fund the mutation controls independently so an exhausted budget cannot
    # substitute for a failed proof check. STWO has no signature operation.
    control_annex = b"\x50" + bytes(131_071)
    control_tx = transport_spend(program, control_annex)
    if not check_spend(vm, control_tx, encoded, proof)[0]:
        raise ValueError("positive proof control failed")
    for label, invalid in altered_streams(profile, chunks):
        reject(label, encoded, invalid, control_tx, program)
    for label, root in zip(("hybrid", "final"), ROOTS, strict=True):
        if root not in program:
            raise ValueError(f"missing {label} circuit commitment")
        changed = program.replace(root, bytes([root[0] ^ 1]) + root[1:])
        reject(f"incorrect {label} circuit commitment", encode_program(changed, encoder, workspace),
               proof, transport_spend(changed, control_annex), changed)
    reject("truncated grammar", encoded[:-1], proof, tx)
    reject("trailing grammar data", encoded + b"\0", proof, tx)
    reject("incorrect decoded commitment", encoded, proof, transport_spend(b""))
    # Two definitions make the raw leaf start with the transport tag. Only
    # the first routine is called, but both definitions must pass the scan.
    def two_routines(unused):
        first = bytes.fromhex("00 00 03 b0 00 00")  # CONST r0, empty
        return b"\x02" + first + bytes([0, 0, len(unused)]) + unused + b"\x02"

    raw = two_routines(bytes.fromhex("b0 00 00"))
    valid, attempts, _, _, _ = check_spend(vm, transport_spend(raw), raw, b"")
    if not valid or attempts != [len(raw)]:
        raise ValueError("tag-like raw routine program failed direct authentication")
    for label, body in (("unused SUCCESS", b"\xf0"), ("unused SIGSITE", bytes.fromhex("b0 1b ff"))):
        illegal = two_routines(body)
        reject(label, illegal, b"", transport_spend(illegal))
    controls = {"rejected": rejected, "funding_annex_bytes": len(annex or b""),
                "wu_below_projected_macro_gsr": 250_067 - reports["encoded"]["transaction_weight"]}
    if diagnostic:
        trace = json.loads(diagnostic.read_bytes())
        if (trace["hint_layout"] != profile["hint_layout"] or trace["diagnostic_checks"] != 31_605 or
                [bytes.fromhex(item) for item in trace["witness"]] != chunks):
            raise ValueError("native diagnostic trace differs from the pinned proof")
        checked = compile_program(trace)
        valid, attempts, authenticated, counters, _ = check_spend(vm, transport_spend(checked), checked, proof)
        if (not valid or authenticated != checked or attempts != [len(checked)] or
                (counters.hash_calls, counters.hash_compression_blocks) != (9_491, 16_278)):
            raise ValueError("native routine verifier rejected the diagnostic trace")
        controls["diagnostic"] = {
            "intermediate_assertions": trace["diagnostic_checks"], "program_bytes": len(checked),
            "program_sha256": sha256(checked).hexdigest(), "work": counters.budget_spent,
        }
    (out / "controls.json").write_text(json.dumps(controls, indent=2) + "\n")
    print(json.dumps({**reports, **controls}, indent=2))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="pinned recursive STWO checkout")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--diagnostic", type=Path, help="upstream differential-reference JSON")
    args = parser.parse_args()
    from routines.build import build_routines
    with TemporaryDirectory(prefix="stwo-routine-replay-") as temp:
        workspace = Path(temp)
        library = build_routines(STUDY, workspace)
        sys.path[:0] = list(map(str, (workspace / "demo", workspace / "interpreter", STUDY.parents[1] / "demo")))
        from conformance import Differential
        encoder = build_encoder(workspace)
        with closing(Differential(library, use_openssl=False, native_curve=False)) as vm:
            replay(vm, args.upstream, encoder, workspace, args.out, args.diagnostic)


if __name__ == "__main__":
    main()
