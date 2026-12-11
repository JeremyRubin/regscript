"""Estimate fixed-word Stwo execution with the original proof and 4h encoder."""
from argparse import ArgumentParser
from contextlib import ExitStack
from hashlib import sha256
import json
from pathlib import Path
from shutil import copy2
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

STUDY = Path(__file__).resolve().parents[1]
DEMO = STUDY.parents[1] / "demo"
sys.path[:0] = [str(STUDY), str(DEMO)]

from ladder.measure import load_reference
from ladder.parse import build_parser, encode
from ladder.wire import decode
from replay import altered_streams, upstream_fixture
from routines import compiler, reference
from script_vm import ScriptFailure
from witness_stream import WitnessStreamError
import register_vm


def measure(upstream, oracle, workspace):
    copy2(DEMO / "register_vm.py", workspace / "word_vm.py")
    copy2(STUDY / "routines/compiler.py", workspace / "word_compiler.py")
    subprocess.run(["patch", "-s", "-p1", "-i", str(STUDY / "routines/word_model.patch")],
                   cwd=workspace, check=True)
    sys.path.insert(0, str(workspace))
    import word_compiler
    import word_vm

    # Signed-magnitude ScriptNum packing and minimal unsigned little-endian
    # packing differ even for positive words whose top byte has bit 7 set.
    for value, signed, unsigned in (
        (0, "", ""), (128, "8000", "80"), (-1, "81", "ff" * 8),
        (-(1 << 63), "00" * 7 + "8080", "00" * 7 + "80"),
    ):
        word = word_vm.word(value)
        packed = (word_vm.pack_word(word, 0), word_vm.pack_word(word, 1))
        if packed != (bytes.fromhex(signed), bytes.fromhex(unsigned)):
            raise ValueError("word packing boundary failed")

    profile, chunks, _ = upstream_fixture(upstream)
    proof = b"".join(chunks)
    parser = build_parser(workspace)
    first_trace = None
    rows = {}
    for name, target, machine, expected in (
        ("current", compiler, register_vm, (105861, 11732, 254569, 490613)),
        ("separate", word_compiler, word_vm, (115874, 11636, 217201, 596740)),
        ("fused", word_compiler, word_vm, (115872, 11634, 212869, 596740)),
    ):
        word_compiler.fused_read = name == "fused"
        program = target.compile_program(profile)
        encoded = encode(program, parser)
        if decode(encoded) != program or (oracle and oracle(encoded) != program):
            raise ValueError(f"{name}: 4h round trip failed")
        trace = []

        def record(message):
            trace.append(message)
            return sha256(message)

        with ExitStack() as scope:
            scope.enter_context(patch.object(reference, "_Machine", machine._Machine))
            scope.enter_context(patch.object(reference, "_scan_success", machine._scan_success))
            with patch.object(machine, "sha256", record):
                report = reference.evaluate(program, proof)
            rejected = []
            for label, stream in altered_streams(profile, chunks):
                try:
                    reference.evaluate(program, stream)
                except (ScriptFailure, WitnessStreamError) as failure:
                    if "budget" in str(failure):
                        raise ValueError(f"{name}: {label} exhausted its budget") from failure
                    rejected.append(label)
                else:
                    raise ValueError(f"{name}: accepted {label}")
        if first_trace is None:
            first_trace = trace
        if trace != first_trace or (len(trace), report["hash_compression_blocks"]) != (9491, 16278):
            raise ValueError(f"{name}: Stwo hash transcript differs")
        if (report["routine_calls"] != 64532 or len(rejected) != 11 or
                (len(program), len(encoded), report["body_dispatches"], report["peak_result_arena_bytes"]) != expected):
            raise ValueError(f"{name}: pinned measurement differs")
        del report["work"]  # The modeled instructions have no calibrated prices.
        rows[name] = {**report, "stream_bytes": len(encoded), "stream_sha256": sha256(encoded).hexdigest(),
                      "rejected": rejected}
    return rows


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="checkout containing the pinned Stwo proof")
    parser.add_argument("--reference-decoder", type=Path, help="published s4h_header.py")
    args = parser.parse_args()
    oracle = load_reference(args.reference_decoder) if args.reference_decoder else None
    with TemporaryDirectory(prefix="stwo-word-model-") as work:
        print(json.dumps(measure(args.upstream, oracle, Path(work)), indent=2))
