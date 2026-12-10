"""Build and replay independently compressed Stwo instruction blocks."""
from argparse import ArgumentParser
from dataclasses import asdict
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from wide_replay import build_interpreter


def replay(upstream, library, out, diagnostic=None):
    from compressed_vm import pack, unpack
    from fips205_spend import make_p2mr_transaction
    from query_loop import compile_query_loop
    from register_vm import REGISTER_WORK_ALLOWANCE, STACK_LEAF_VERSION, _scan_success
    from replay import ROOTS, UPSTREAM_COMMIT, altered_streams, require_rejection, upstream_fixture
    from script_vm import serialize_witness
    from streaming_vm import (
        MAX_BLOCK_BYTES, ONE_PASS_LEAF, RAW_BLOCK, STREAM_WORK_RATE, TWO_PASS_LEAF,
        block_frames, pack_blocks,
    )

    variants = (
        ("stream_two_pass", TWO_PASS_LEAF, 65536, False, False),
        ("stream_two_pass_small", TWO_PASS_LEAF, 24576, False, False),
        ("stream_one_pass", ONE_PASS_LEAF, 65536, False, False),
        ("stream_small_blocks", ONE_PASS_LEAF, 32768, False, False),
        ("stream_raw_loop", ONE_PASS_LEAF, 65536, True, False),
        ("stream_flat", ONE_PASS_LEAF, 65536, False, True),
    )
    sys.path.insert(0, str(library.parents[1]))
    from conformance import Differential

    profile, chunks, baseline = upstream_fixture(upstream)
    stream = b"".join(chunks)
    checked = json.loads(diagnostic.read_text()) if diagnostic is not None else None
    if checked is not None and (checked["hint_layout"] != profile["hint_layout"] or
                                [bytes.fromhex(item) for item in checked["witness"]] != chunks or
                                checked["diagnostic_checks"] != 31_605):
        raise ValueError("diagnostic differs from the pinned proof")

    def compile_program(source, flat, page_bytes):
        program, _, _, _, _ = compile_query_loop(
            source, page_bytes=page_bytes, read_loops=True,
            wide_queries=not flat, minimum_repeat=257 if flat else 2,
        )
        ends = []
        if _scan_success(program, 0, len(program), streaming=True, instruction_ends=ends):
            raise ValueError("generated program contains SUCCESS")
        return program, ends

    def spend_for(program, leaf):
        return make_p2mr_transaction(program, leaf_version=leaf, sibling_hash=None, output_scriptpubkey=None)

    def execute(encoded, leaf, witness=stream):
        spend = spend_for(encoded, leaf)
        return vm.execute(encoded, [witness], spend.control_block, sighash_context=spend.context)

    def reject(name, encoded, leaf, witness=b""):
        return require_rejection(vm.execute, name, encoded, witness, spend_for(encoded, leaf))

    def raw_frame(body):
        return (RAW_BLOCK | len(body)).to_bytes(4, "little") + body

    vm = Differential(library, use_openssl=False, native_curve=False)
    try:
        # A marker in a subsequent block overrides a failing VERIFY only in the two-pass leaf.
        success = raw_frame(b"\xb0\x13\x20") + raw_frame(b"\xf0")
        execute(success, TWO_PASS_LEAF, b"")
        reject("SUCCESS in the one-pass leaf", success, ONE_PASS_LEAF)
        skipped_marker = raw_frame(bytes.fromhex("b0 14 11 03 01 b0 13 20 f0"))
        execute(skipped_marker, TWO_PASS_LEAF, b"")
        reject("SUCCESS in an untaken branch", skipped_marker, ONE_PASS_LEAF)
        common_cases = {
            "truncated header": b"\x01\0\0",
            "empty block": bytes(4),
            "split instruction": raw_frame(b"\xc0") + raw_frame(b"\x20"),
            "block expansion exceeds cap": b"\x05\0\0\0" + (MAX_BLOCK_BYTES + 1).to_bytes(4, "little") + b"\0",
            "invalid compressed payload": b"\x05\0\0\0\x02\0\0\0\x20",
            "SIGSITE in a block": raw_frame(b"\xb0\x1b\x20"),
            "malformed frame after marker": raw_frame(b"\xf0") + bytes(4),
        }
        for leaf in (TWO_PASS_LEAF, ONE_PASS_LEAF):
            for name, encoded in common_cases.items():
                reject(name, encoded, leaf)

        compiled = {}
        for flat in (False, True):
            program, ends = compile_program(profile, flat, 128)
            full = pack(program, long_matches=flat)
            original = execute(full, STACK_LEAF_VERSION)
            _, expansion = unpack(full, original.budget_spent)
            checked_program = compile_program(checked, flat, 32) if checked is not None else None
            compiled[flat] = program, ends, original, expansion, checked_program

        for name, leaf, block_bytes, raw_loops, flat in variants:
            program, ends, original, original_expansion, checked_program = compiled[flat]
            encoded = pack_blocks(program, ends, block_bytes, raw_loops=raw_loops)
            result = execute(encoded, leaf)
            frames = list(block_frames(encoded))
            work = len(frames)
            decoded = bytearray()
            for raw, block, _ in frames:
                if not raw:
                    block, charge = unpack(block, result.budget_spent)
                    work += charge
                decoded.extend(block)
            if decoded != program:
                raise ValueError("framing changed the bytecode")
            expansion = (2 if leaf == TWO_PASS_LEAF else 1) * work
            if (result.budget_spent - expansion != original.budget_spent - original_expansion or
                    result.decoded_positions != original.decoded_positions or
                    result.hash_calls != baseline["execution"]["sha256_calls"] or
                    result.hash_compression_blocks != original.hash_compression_blocks):
                raise ValueError("streaming changed execution counters")

            rejected = [reject(label, encoded, leaf, mutated)
                        for label, mutated in altered_streams(profile, chunks)]
            for part, root in zip(("hybrid", "final"), ROOTS, strict=True):
                mutated = program.replace(root, bytes([root[0] ^ 1]) + root[1:])
                rejected.append(reject(f"incorrect {part} circuit commitment",
                                       pack_blocks(mutated, ends, block_bytes, raw_loops=raw_loops), leaf, stream))
            rejected.append(reject("truncated final block", encoded[:-1], leaf, stream))
            if checked_program is not None:
                execute(pack_blocks(*checked_program, block_bytes, raw_loops=raw_loops), leaf)

            spend = spend_for(encoded, leaf)
            witness = serialize_witness([stream, encoded, spend.control_block])
            transaction = spend.serialize(witness)
            report = {
                "reference_commit": UPSTREAM_COMMIT,
                "regscript": {
                    "leaf_version": f"{leaf:02x}",
                    "repeat_mode": "flat" if flat else "wide",
                    "target_block_bytes": block_bytes,
                    "compressed_blocks": sum(not raw for raw, _, _ in frames),
                    "raw_blocks": sum(raw for raw, _, _ in frames),
                    "program_bytes": len(encoded),
                    "decoded_program_bytes": len(program),
                    "decoded_program_sha256": sha256(program).hexdigest(),
                    "peak_decode_buffer_bytes": max((size for raw, _, size in frames if not raw), default=0),
                    "decode_and_framing_work": expansion,
                    "serialized_witness_bytes": len(witness),
                    "transaction_weight": len(transaction) + 3 * len(spend.serialize()),
                    "work_per_witness_byte": STREAM_WORK_RATE,
                    "work_remaining_at_four": REGISTER_WORK_ALLOWANCE + 4 * len(witness) - result.budget_spent,
                    **asdict(result),
                },
                "interpreters": ["Python", "C"],
                "negative_cases_rejected": [*common_cases, *rejected],
                "native_intermediate_checks": checked["diagnostic_checks"] if checked is not None else 0,
            }
            if leaf == ONE_PASS_LEAF:
                report["negative_cases_rejected"].extend(("SUCCESS in the one-pass leaf",
                                                          "SUCCESS in an untaken branch"))
            target = out / name
            target.mkdir(parents=True, exist_ok=True)
            (target / "spend.hex").write_text(transaction.hex() + "\n")
            (target / "report.json").write_text(json.dumps(report, indent=2) + "\n")
            print(name, json.dumps(report["regscript"]), flush=True)
    finally:
        vm.close()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    parser.add_argument("--out", type=Path, default=Path("build/stwo-streaming"))
    parser.add_argument("--diagnostic", type=Path)
    args = parser.parse_args()
    study = Path(__file__).resolve().parent
    with TemporaryDirectory(prefix="regscript-streaming-") as directory:
        workspace = Path(directory)
        library = build_interpreter(study, workspace, repeat_mode="wide", compressed=True, streaming=True)
        env = dict(os.environ, PYTHONPATH=os.pathsep.join(map(str, (workspace / "demo", study, study.parents[1] / "demo"))))
        command = [sys.executable, "-B", "-c",
                   "import sys, register_vm; from pathlib import Path; "
                   "from streaming_replay import replay; replay(*map(Path, sys.argv[1:]))",
                   str(args.upstream), str(library), str(args.out)]
        if args.diagnostic:
            command.append(str(args.diagnostic))
        subprocess.run(command, env=env, check=True)


if __name__ == "__main__":
    main()
