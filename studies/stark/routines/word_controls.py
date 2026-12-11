"""Replay native LE32-read and logical-shift controls with the standard Stwo compiler."""
from argparse import ArgumentParser
from contextlib import closing
from hashlib import sha256
import json
from pathlib import Path
from shutil import copy2
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

STUDY = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(STUDY))
from ladder.measure import load_reference
from ladder.parse import build_parser, encode
from ladder.wire import decode
from routines.build import build_routines


def compile_control(profile, mode):
    from routines import compiler
    from stwo import AUX, PRIME, TMP, PolicyOp, as_big_endian, lower, policy_op, slice_bits

    def lower_control(step, inputs, outputs):
        if mode == "load" and step.op == "read_num":
            dst, = outputs
            return (bytes((0xb0 | dst, 0x2b)) + policy_op(PolicyOp.LT, TMP, dst, PRIME)
                    + policy_op(PolicyOp.VERIFY, 0, TMP))
        code = lower(step, inputs, outputs)
        if mode == "shift" and step.op == "mod":
            src = inputs[0]
            # Replace only the proven M31 high-half extraction. The mask,
            # addition and conditional final reduction use the original code.
            extract = (as_big_endian(src, 8) + slice_bits(TMP, AUX, 2, 31, 4)
                       + policy_op(PolicyOp.BYTEREV, TMP, TMP))
            if code.startswith(extract):
                return bytes((0xb0 | TMP, 0x2a, src, 31)) + code[len(extract):]
        return code

    with patch.object(compiler, "lower", lower_control):
        return compiler.compile_program(profile)


def replay(upstream, out, reference, workspace):
    library = build_routines(STUDY, workspace)
    subprocess.run(["patch", "-s", "-p1", "-i", str(STUDY / "routines/word_controls.patch")],
                   cwd=workspace, check=True)
    subprocess.run(["make", "-B", "-s", "-C", str(workspace / "interpreter"), "build/libregister.so"], check=True)
    sys.path[:0] = list(map(str, (workspace / "demo", workspace / "interpreter", STUDY.parents[1] / "demo")))
    from conformance import Differential
    from replay import altered_streams, upstream_fixture
    from transport_replay import check_spend, transport_spend

    profile, chunks, _ = upstream_fixture(upstream)
    proof = b"".join(chunks)
    parser = build_parser(workspace)
    out.mkdir(parents=True, exist_ok=True)
    results = {}
    with closing(Differential(library, use_openssl=False, native_curve=False)) as vm:
        for mode in ("baseline", "shift", "load"):
            program = compile_control(profile, mode)
            tx = transport_spend(program)
            valid, attempts, authenticated, result, witness = check_spend(vm, tx, program, proof)
            if not valid or attempts != [len(program)] or authenticated != program:
                raise ValueError(f"{mode}: failed to authenticate and execute the pinned program")
            if (result.hash_calls, result.hash_compression_blocks) != (9491, 16278):
                raise ValueError(f"{mode}: changed verifier hash counts")
            rejected = []
            for label, invalid in altered_streams(profile, chunks):
                accepted, _, committed, _, _ = check_spend(vm, tx, program, invalid)
                if accepted or committed != program:
                    raise ValueError(f"{mode}: failed proof rejection control {label}")
                rejected.append(label)
            stream = encode(program, parser)
            if decode(stream) != program or (reference and reference(stream) != program):
                raise ValueError(f"{mode}: 4h round trip failed")
            (out / f"{mode}.hex").write_text(tx.serialize(witness).hex() + "\n")
            results[mode] = {"program_bytes": len(program), "4h_bytes": len(stream),
                             "program_sha256": sha256(program).hexdigest(),
                             "body_dispatches": result.decoded_positions, "hash_calls": result.hash_calls,
                             "hash_compression_blocks": result.hash_compression_blocks, "rejected": rejected}
    copy2(library, out / library.name)
    (out / "controls.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="checkout containing the pinned Stwo proof")
    parser.add_argument("--out", type=Path, required=True, help="write raw spend hex, native library and receipts")
    parser.add_argument("--reference-decoder", type=Path, help="also verify with the published 4h decoder")
    args = parser.parse_args()
    reference = load_reference(args.reference_decoder) if args.reference_decoder else None
    with TemporaryDirectory(prefix="stwo-word-controls-") as directory:
        replay(args.upstream, args.out, reference, Path(directory))
