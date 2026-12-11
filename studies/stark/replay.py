"""Run the Recursive Stwo verifier against the proof in the upstream GSR spend."""
from argparse import ArgumentParser
from dataclasses import asdict
from hashlib import sha256
from itertools import accumulate
import json
from pathlib import Path
import sys

from stwo import DEFAULT_PAGE_BYTES, P, compile_profile
from fips205_spend import make_p2mr_transaction
from inline_repeat import MAX_BLOCK_WEIGHT, read_compact_size
from register_vm import REGISTER_WORK_ALLOWANCE, STACK_LEAF_VERSION, _scan_success, execute_register, register_work_budget
from script_vm import ScriptFailure, serialize_witness

UPSTREAM_COMMIT = "a10f734e3df355d4db4c45fb9c42f25bc0b50c9c"
PROFILE_HASH = "cb4c68dac95b296a8a3288d65fe52ce3bb248269a1bf61bb112661ea7e40a8df"
STREAM_HASH = "ef538d521bf5070b9a3286cf39565b42049e0bf3337b8403e9d2ba4413fdcb55"
STANDARD_WEIGHT = 400_000
ROOTS = (
    bytes.fromhex("88d94cb6dd4f967ca786fdc7f14dd116947d76480131d3ba39102db4bf917080"),
    bytes.fromhex("d298373351a8a964ab461c5f657c61b83c2ef6cfa95baec14fa6d72c455e6fbb"),
)


def upstream_fixture(root):
    """Read the original proof/hint chunks directly from the mined spend."""
    root = root / "recursive-stwo"
    profile = (root / "profiles/bws-v1.json").read_bytes()
    if sha256(profile).hexdigest() != PROFILE_HASH:
        raise ValueError(f"expected the frozen Recursive Stwo profile at {UPSTREAM_COMMIT}")
    profile = json.loads(profile)["compiled"]
    transaction = bytes.fromhex((root / "reports/spend.hex").read_text())
    report = json.loads((root / "reports/cost-report.json").read_text())

    def compact(pos):
        return read_compact_size(transaction, pos, len(transaction))

    def blob(pos):
        size, start = compact(pos)
        end = start + size
        if end > len(transaction):
            raise ValueError("truncated transaction")
        return transaction[start:end], end

    if transaction[4:6] != b"\0\1":
        raise ValueError("expected witness serialization")
    count, pos = compact(6)
    if count != 1:
        raise ValueError("expected one input")
    _, pos = blob(pos + 36)  # Outpoint, then scriptSig.
    count, pos = compact(pos + 4)  # Skip sequence.
    if count != 1:
        raise ValueError("expected one output")
    _, pos = blob(pos + 8)  # Amount, then scriptPubKey.
    witness_begin = pos
    count, pos = compact(pos)
    witness = []
    for _ in range(count):
        item, pos = blob(pos)
        witness.append(item)
    if pos + 4 != len(transaction):
        raise ValueError("unexpected bytes after transaction witness")
    chunks, program, control = witness[:-2], witness[-2], witness[-1]
    if len(control) != 33 or sha256(program).hexdigest() != report["script_sha256"]:
        raise ValueError("GSR spend disagrees with its saved report")
    if sha256(b"".join(chunks)).hexdigest() != STREAM_HASH:
        raise ValueError("unexpected GSR proof stream")
    if len(program) != report["script_bytes"] or sum(map(len, chunks)) != report["witness_payload_bytes"]:
        raise ValueError("GSR script or witness size disagrees with the report")
    weight = 4 * (len(transaction) - (pos - witness_begin) - 2) + (pos - witness_begin) + 2
    if weight != report["transaction_weight"]:
        raise ValueError("GSR spend weight disagrees with its saved report")
    return profile, chunks, report


def make_spend(program):
    return make_p2mr_transaction(program, leaf_version=STACK_LEAF_VERSION,
                                 sibling_hash=None, output_scriptpubkey=None)


def altered_streams(compiled, chunks):
    stream = b"".join(chunks)
    starts = list(accumulate(map(len, chunks), initial=0))
    layout = compiled["hint_layout"]

    def mutate(index, replacement=None):
        chunk, offset, length, _ = layout[index]
        start = starts[chunk] + offset
        data = stream[start:start + length]
        if replacement is None:
            replacement = bytes([data[0] ^ 1]) + data[1:]
        return stream[:start] + replacement + stream[start + length:]

    # Mutate the already-prepared proof. The native prover is out of the loop.
    for label in ("commitment", "inverse_hint", "last_layer_poly",
                  "delegated_decommit_preprocessed_input_"):
        position = next(i for i, labels in enumerate(compiled["hint_labels"])
                        if any(label in name for name in labels))
        yield label, mutate(position)
    for nonce, position in enumerate(i for i, entry in enumerate(layout) if entry[2] == 8):
        yield f"grinding nonce {nonce}", mutate(position)
    last_query = compiled["sections"][-1][1]
    position = next(i for i, entry in enumerate(layout) if entry[0] == last_query)
    yield "last query opening", mutate(position)
    numeric = next(i for i, entry in enumerate(layout) if entry[3])
    yield "field word equals modulus", mutate(numeric, P.to_bytes(4, "little"))
    yield "field word exceeds signed range", mutate(numeric, b"\xff" * 4)
    yield "truncated stream", stream[:-1]
    yield "surplus stream byte", stream + b"\0"


def require_rejection(execute, name, program, stream, spend):
    try:
        execute(program, [stream], spend.control_block, sighash_context=spend.context)
    except ScriptFailure:
        return name
    raise ValueError(f"mutated fixture accepted: {name}")


def measure(execute, profile, chunks, baseline, *, page_bytes, read_loops=False,
            query_loop=False, compressed=False, diagnostic=None, repeat_mode="wide",
            minimum_repeat=2, long_matches=False, copy_records=False):
    from compressed_vm import COMPRESSED_LEAF_VERSION, COPY_LEAF_VERSION, WORK_PER_WITNESS_BYTE, pack, unpack

    if (long_matches or copy_records) and not compressed:
        raise ValueError("selecting a compression format requires the compressed leaf")
    compression_leaf = COPY_LEAF_VERSION if copy_records else COMPRESSED_LEAF_VERSION
    staged_leaf = STACK_LEAF_VERSION in (COMPRESSED_LEAF_VERSION, COPY_LEAF_VERSION)
    if compressed != staged_leaf or (compressed and STACK_LEAF_VERSION != compression_leaf):
        raise ValueError("compression requires the dedicated experimental VM")
    repeat_floor = 257 if repeat_mode == "flat" else minimum_repeat

    def encode(program):
        return pack(program, long_matches=long_matches, copy_records=copy_records) if compressed else program

    def compile_program(compiled, spill_page_bytes):
        if query_loop:
            from query_loop import compile_query_loop

            return compile_query_loop(compiled, page_bytes=spill_page_bytes, read_loops=read_loops,
                                      wide_queries=repeat_mode == "wide", minimum_repeat=repeat_floor)
        program, operations, peak = compile_profile(compiled, page_bytes=spill_page_bytes,
                                                    read_loops=read_loops)
        return program, operations, peak, None, None

    program, operations, peak, loop_stats, short_loops = compile_program(profile, page_bytes)
    if _scan_success(program, 0, len(program)):
        raise ValueError("generated verifier contains a SUCCESS instruction")
    encoded = encode(program)
    spend = make_spend(encoded)
    stream = b"".join(chunks)
    result = execute(encoded, [stream], spend.control_block, sighash_context=spend.context)
    if result.hash_calls != baseline["execution"]["sha256_calls"]:
        raise ValueError("different number of SHA-256 calls from the baseline")
    rejected = [require_rejection(execute, name, encoded, mutated, spend)
                for name, mutated in altered_streams(profile, chunks)]
    for part, root in zip(("hybrid", "final"), ROOTS, strict=True):
        if root not in program:
            raise ValueError(f"missing fixed {part} preprocessed commitment")
        mutated = encode(program.replace(root, bytes([root[0] ^ 1]) + root[1:]))
        rejected.append(require_rejection(execute, f"incorrect {part} circuit commitment",
                                          mutated, stream, make_spend(mutated)))

    if compressed:
        corrupt = {
            "compressed block truncated": encoded[:-1],
            "expanded length exceeds limit": (MAX_BLOCK_WEIGHT + 1).to_bytes(4, "little") + encoded[4:],
            "expanded length differs from declaration": (len(program) + 1).to_bytes(4, "little") + encoded[4:],
        }
        if not copy_records:
            corrupt["match refers before program start"] = b"\x04\0\0\0\0\x01\0\0"
        for name, mutated in corrupt.items():
            rejected.append(require_rejection(execute, name, mutated, stream, make_spend(mutated)))

        if copy_records:
            # An overlapping copy repeats a valid equality check on an empty stream.
            literal = b"\x08\0\0\0\x02\0\xc0\x20"
            valid = literal + b"\x06\x80\x02\0\0"
            small_spend = make_spend(valid)
            execute(valid, [b""], small_spend.control_block, sighash_context=small_spend.context)
            malformed = {
                "truncated record header": valid + b"\0",
                "zero-length record": valid + b"\0\0",
                "truncated copy distance": valid[:-1],
                "zero copy distance": literal + b"\x06\x80\0\0\0",
                "copy refers before program start": literal + b"\x06\x80\x03\0\0",
                "copy exceeds expanded size": literal + b"\x07\x80\x02\0\0",
            }
            for name, mutated in malformed.items():
                rejected.append(require_rejection(execute, name, mutated, b"", make_spend(mutated)))
        elif long_matches:
            # A four-byte match could fill the entire program with valid
            # equality checks. Its long encoding must fail even on an empty stream.
            literal = b"\x08\0\0\0\x40" + b"\xc0\x20" * 2 + b"\0\0"
            malformed = {
                "nonminimal long match": literal + b"\x04\0\0\0",
                "truncated long match": literal + b"\x04\0",
            }
            for name, mutated in malformed.items():
                rejected.append(require_rejection(execute, name, mutated, b"", make_spend(mutated)))

        body = b"\xb0\x15\x20"  # MOVE r0, empty. The stream stays empty.
        if repeat_mode == "flat" or minimum_repeat > 2:
            below_minimum = 2 if repeat_mode == "flat" else minimum_repeat - 1
            mutated = encode(bytes((0x50, below_minimum - 1, len(body))) + body)
            name = "decoded REPEAT in flat leaf" if repeat_mode == "flat" else "REPEAT below the minimum count"
            rejected.append(require_rejection(execute, name, mutated, b"", make_spend(mutated)))
            if repeat_mode != "flat":
                at_minimum = encode(bytes((0x50, minimum_repeat - 1, len(body))) + body)
                loop_spend = make_spend(at_minimum)
                execute(at_minimum, [b""], loop_spend.control_block, sighash_context=loop_spend.context)

    diagnostic_checks = 0
    if diagnostic is not None:
        if (diagnostic["hint_layout"] != profile["hint_layout"]
                or [bytes.fromhex(item) for item in diagnostic["witness"]] != chunks
                or diagnostic["diagnostic_checks"] != 31_605):
            raise ValueError("native diagnostic fixture differs from the pinned profile")
        # The added oracle checks allocate a different set of temporaries.
        diagnostic_page_bytes = 32 if query_loop else page_bytes
        checked_program, _, _, _, _ = compile_program(diagnostic, diagnostic_page_bytes)
        if _scan_success(checked_program, 0, len(checked_program)):
            raise ValueError("diagnostic program contains a SUCCESS instruction")
        checked_encoded = encode(checked_program)
        checked_spend = make_spend(checked_encoded)
        execute(checked_encoded, [stream], checked_spend.control_block,
                sighash_context=checked_spend.context)
        diagnostic_checks = diagnostic["diagnostic_checks"]

    witness = serialize_witness([stream, encoded, spend.control_block])
    transaction = spend.serialize(witness)
    weight = 3 * len(spend.serialize()) + len(transaction)
    report = {
        "reference_commit": UPSTREAM_COMMIT,
        "gsr": {
            "program_bytes": baseline["script_bytes"],
            "proof_and_hint_bytes": baseline["witness_payload_bytes"],
            "transaction_weight": baseline["transaction_weight"],
            "varops": baseline["execution"]["varops"],
            "varops_budget": baseline["execution"]["budget"],
            "hash_calls": baseline["execution"]["sha256_calls"],
        },
        "regscript": {
            "program_sha256": sha256(encoded).hexdigest(),
            "program_bytes": len(encoded),
            "operation_bytes": operations,
            "register_setup_and_spill_bytes": len(program) - operations,
            "proof_and_hint_bytes": len(stream),
            "transaction_weight": weight,
            "serialized_witness_bytes": len(witness),
            "standard_weight": weight <= STANDARD_WEIGHT,
            "spill_page_bytes": page_bytes,
            "read_loops": read_loops,
            "wide_query_loop": loop_stats,
            "leaf_version": f"{STACK_LEAF_VERSION:02x}",
            "peak_stack_cells": peak,
            **asdict(result),
        },
        "negative_cases_rejected": rejected,
        "native_intermediate_checks": diagnostic_checks,
    }
    if query_loop:
        report["regscript"].update(
            repeat_mode=repeat_mode,
            minimum_repeat_count=minimum_repeat if repeat_mode != "flat" else None,
            short_repeat_sites=short_loops,
        )
    if compressed:
        decoded, expansion_work = unpack(encoded, result.budget_spent + result.budget_remaining,
                                         copy_records=copy_records)
        if decoded != program:
            raise ValueError("compressed program does not round-trip")
        counters = report["regscript"]
        chargeable_work = result.budget_spent - REGISTER_WORK_ALLOWANCE
        counters.update(
            decoded_program_bytes=len(program),
            decoded_program_sha256=sha256(program).hexdigest(),
            decoded_operation_bytes=counters.pop("operation_bytes"),
            decoded_register_setup_and_spill_bytes=counters.pop("register_setup_and_spill_bytes"),
            expansion_work=expansion_work,
            long_matches=long_matches,
            copy_records=copy_records,
            execution_work=result.budget_spent - expansion_work,
            work_per_witness_byte=WORK_PER_WITNESS_BYTE,
            minimum_work_per_byte=(chargeable_work + len(witness) - 1) // len(witness),
            base_leaf_work_budget=register_work_budget(len(witness)),
        )
    if diagnostic_checks:
        report["diagnostic_spill_page_bytes"] = diagnostic_page_bytes
    return report, encoded, transaction


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="checkout of the pinned GSR repository")
    parser.add_argument("--c-library", type=Path, help="also require C interpreter agreement")
    parser.add_argument("--diagnostic", type=Path, help="upstream native diagnostic bundle")
    parser.add_argument("--page-bytes", type=int, default=DEFAULT_PAGE_BYTES)
    parser.add_argument("--read-loops", action="store_true", help="fold adjacent fixed-width reads")
    parser.add_argument("--query-loop", action="store_true", help="fold queries with the experimental VM")
    parser.add_argument("--compressed", action="store_true", help="measure the experimental compressed leaf")
    parser.add_argument("--repeat-mode", choices=("wide", "short", "flat"), default="wide")
    parser.add_argument("--minimum-repeat", type=int, default=2)
    codec = parser.add_mutually_exclusive_group()
    codec.add_argument("--long-matches", action="store_true")
    codec.add_argument("--copy-records", action="store_true")
    parser.add_argument("--out", type=Path, help="write the compiled program and measurement files")
    args = parser.parse_args()
    if (args.long_matches or args.copy_records) and not args.compressed:
        parser.error("selecting a compression format requires --compressed")

    profile, chunks, baseline = upstream_fixture(args.upstream)
    diagnostic = json.loads(args.diagnostic.read_text()) if args.diagnostic else None
    vm = None
    if args.c_library:
        sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "interpreter"))
        from conformance import Differential

        vm = Differential(args.c_library, use_openssl=False, native_curve=False)
    try:
        report, program, transaction = measure(vm.execute if vm else execute_register,
                                               profile, chunks, baseline, page_bytes=args.page_bytes,
                                               read_loops=args.read_loops, query_loop=args.query_loop,
                                               compressed=args.compressed, diagnostic=diagnostic,
                                               repeat_mode=args.repeat_mode, minimum_repeat=args.minimum_repeat,
                                               long_matches=args.long_matches, copy_records=args.copy_records)
    finally:
        if vm:
            vm.close()
    report["interpreters"] = ["Python", "C"] if vm else ["Python"]
    output = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        (args.out / "program.bin").write_bytes(program)
        (args.out / "spend.hex").write_text(transaction.hex() + "\n")
        (args.out / "report.json").write_text(output)
    print(output, end="")


if __name__ == "__main__":
    main()
