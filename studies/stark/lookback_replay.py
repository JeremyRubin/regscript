"""Replay Stwo through the 16 KiB codec and restartable wide-loop leaf."""
from argparse import ArgumentParser
import ctypes as C
from hashlib import sha256
import json
from pathlib import Path
from statistics import median
import struct
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from wide_replay import build_interpreter


REGISTER_LEAF = 0xe8
OP_DECOMPRESS = 0xf4
BLOCK_SHIFTS = (14, 15, 16)
PROBE_ANNEX = b"\x50" + bytes(524_287)


def frame_header(length, shift):
    return struct.pack("<BIB", OP_DECOMPRESS, length, shift)


def compare(upstream, library, out, diagnostic, refill_bench, repeat_tradeoff):
    from compare_fips205 import funding_annex
    from compressed_vm import pack, unpack
    from conformance import Authenticate, Differential, Digest, Domain, Host, Result, Schnorr, Sighash, Span
    from conformance import Verifier, python_digest
    from fips205_spend import make_p2mr_transaction
    from query_loop import compile_query_loop
    from register_fips205 import ITERATION, emit, static_repeat
    from register_vm import Op, PolicyOp, STACK_LEAF_VERSION, _scan_success, policy_const, policy_if, policy_op
    from register_vm import register_witness_for_work
    from replay import ROOTS, altered_streams, upstream_fixture
    from script_vm import ScriptFailure, serialize_witness

    class Stats(C.Structure):
        _fields_ = [(key, C.c_uint32) for key in ("work", "decoded_bytes", "decodes")]

    vm = Differential(library, use_openssl=False, native_curve=False)
    try:
        lib = vm.lib
        for symbol in ("rs_lz4_encode", "rs_lookback_frame"):
            encoder = getattr(lib, symbol)
            encoder.restype = C.c_size_t
            encoder.argtypes = [C.c_void_p, Span, C.c_void_p, C.c_size_t]
        lib.rs_verify_lookback.restype = C.c_bool
        lib.rs_verify_lookback.argtypes = [C.c_void_p, C.POINTER(Verifier), C.POINTER(Span),
            C.c_size_t, C.POINTER(Result), C.c_void_p, C.c_size_t, C.POINTER(Stats)]
        class Encoder(C.Structure):
            _fields_ = [("positions", C.c_uint32 * 8192), ("previous", C.c_uint16 * 16384)]

        match_table = Encoder()
        caches = {shift: C.create_string_buffer(1 << shift) for shift in BLOCK_SHIFTS}

        def encode(encoder, payload, capacity):
            output = C.create_string_buffer(capacity)
            size = encoder(C.byref(match_table), Span.of(payload), output, capacity)
            if not size:
                raise ValueError("codec encoding failed")
            return output.raw[:size]

        def frame(program, shift):
            frame_size = 1 << shift
            return frame_header(len(program), shift) + b"".join(
                encode(lib.rs_lookback_frame, program[i:i + frame_size], frame_size + 4)
                for i in range(0, len(program), frame_size))

        def spend_for(program, leaf, annex=None):
            return make_p2mr_transaction(program, annex, leaf_version=leaf,
                                         sibling_hash=None, output_scriptpubkey=None)

        def execute(program, stream, annex=None, *, framed=True):
            tx = spend_for(program, REGISTER_LEAF, annex)
            host = Host(tx.context)

            def authenticate(_, wire, control, attached_annex):
                if (annex or b"") != attached_annex.bytes():
                    return False
                host.program = wire.bytes()
                try:
                    tx.context.authenticate_leaf(host.program, control.bytes())
                except ScriptFailure:
                    return False
                return True

            verifier = Verifier(None, tx.context.version, tx.context.lock_time,
                                int.from_bytes(tx.context.input_sequence, "little"),
                                host.callback(Authenticate, authenticate), host.callback(Sighash, host.sighash),
                                host.callback(Digest, python_digest), vm.chain,
                                host.callback(Domain, host.domain), host.callback(Schnorr, host.schnorr))
            witness = [stream, program, tx.control_block] + ([annex] if annex is not None else [])
            spans = (Span * len(witness))(*map(Span.of, witness))
            result, stats = Result(), Stats()
            if framed:
                cache = caches.get(program[5] if len(program) >= 6 else None, caches[max(BLOCK_SHIFTS)])
                valid = lib.rs_verify_lookback(vm.workspace, C.byref(verifier), spans, len(spans), C.byref(result),
                                               cache, len(cache), C.byref(stats))
            else:
                valid = vm.verify(verifier, spans, C.byref(result))
            if host.error:
                raise host.error
            if lib.rs_workspace_error(vm.workspace):
                raise ValueError("lookback workspace error")
            return (result.report(), stats) if valid else None

        def funded(program, stream, probe_annex=PROBE_ANNEX):
            tx = spend_for(program, REGISTER_LEAF)
            natural = execute(program, stream)
            if natural is not None:
                return tx, *natural
            probe = execute(program, stream, probe_annex)
            if probe is None:
                raise ValueError("lookback verifier failed with a funded budget")
            annex = funding_annex([stream, program, tx.control_block], register_witness_for_work(probe[0].budget_spent))
            result = execute(program, stream, annex)
            if annex is None or result is None or result[0].budget_spent != probe[0].budget_spent:
                raise ValueError("lookback funding disagreed with the work quote")
            if execute(program, stream, annex[:-1] or None) is not None:
                raise ValueError("lookback accepted an underfunded witness")
            return spend_for(program, REGISTER_LEAF, annex), *result

        def verified(label, code, stream=b""):
            value = execute(frame(code, 14), stream, PROBE_ANNEX)
            if value is None:
                raise ValueError(f"lookback rejected {label}")
            return value[0]

        def rejected(label, encoded, stream=b""):
            if execute(encoded, stream, PROBE_ANNEX) is not None:
                raise ValueError(f"lookback accepted {label}")

        def eq_literal(reg, value):
            return emit(Op.VERIFY_EQUAL, reg, 0xff, len(value), *value)

        def execution_counters(result, expansion):
            return (result.budget_spent - expansion, result.decoded_positions, result.hash_calls,
                    result.hash_compression_blocks)

        def whole_counters(code, stream):
            whole = pack(code)
            tx = spend_for(whole, STACK_LEAF_VERSION, PROBE_ANNEX)
            result = vm.execute(whole, [stream], tx.control_block, sighash_context=tx.context,
                                annex=PROBE_ANNEX)
            _, expansion = unpack(whole, result.budget_spent)
            return execution_counters(result, expansion)

        def compare_control(label, code, stream):
            expected = whole_counters(code, stream)
            for shift in BLOCK_SHIFTS:
                value = execute(frame(code, shift), stream, PROBE_ANNEX)
                if value is None or execution_counters(value[0], value[1].work) != expected:
                    raise ValueError(f"{label} disagreed with the flat verifier at shift {shift}")
            return expected[1]

        move = policy_op(PolicyOp.MOVE, 0, 0x20)
        prefix = move * 5461  # The next instruction starts one byte before a frame boundary.
        read = emit(Op.READ, 1, 1)
        value = b"x" * 520
        verified("cross-frame CONST", prefix + policy_const(1, value) + policy_const(2, value) +
                 policy_op(PolicyOp.EQUAL, 3, 1, 2) + policy_op(PolicyOp.VERIFY, 0, 3))
        verified("cross-frame SIGSITE", prefix + policy_op(PolicyOp.SIGSITE, 0, 0xfe, 3) +
                 eq_literal(3, (5461).to_bytes(4, "big")))
        verified("cross-frame IF", prefix + policy_if(0x11, read, move * 5600 + b"\xb0\x13\x20") +
                 eq_literal(1, b"z"), b"z")
        body = read + move * 5500
        def wide(count, length):
            return b"\x51" + bytes([count - 1]) + length.to_bytes(3, "little")

        for count in (1, 2):
            suffix = eq_literal(1, b"bc"[count-1:count])
            verified(f"WIDEREPEAT {count}", prefix + wide(count, len(body)) + body + suffix, b"bc"[:count])
            verified(f"short REPEAT {count}", static_repeat(count, read) + suffix, b"bc"[:count])
        min_body = emit(Op.VERIFY_EQUAL, 0, 0x20) * 128
        save_site = policy_op(PolicyOp.SIGSITE, 0, 0xfe, 3)
        verified("WIDEREPEAT length split across frames", move * 5460 + wide(1, 256) + min_body)
        verified("256 visits of the minimum wide body",
                 wide(256, len(min_body)) + min_body + save_site + eq_literal(3, b"\x00\x00\x80\x00"))
        rejected("body shorter than WIDEREPEAT minimum", frame(wide(1, 255) + b"\xf0" + bytes(254), 14))
        rejected("wide body exceeds enclosing IF arm",
                 frame(policy_if(0x11, wide(1, 256) + min_body[:-1], move), 14))
        from curves.run import descriptor
        # The descriptor starts in one frame, spans the next, and remains
        # selected after another frame evicts that bytecode.
        wire = descriptor("p521")
        code = (prefix + policy_op(PolicyOp.LOADCURVE, 0) + wire + move * 5500
                + policy_const(0, (3).to_bytes(66, "big"))
                + policy_const(1, bytes(132)) + policy_const(2, bytes(32))
                + policy_op(PolicyOp.BIP340SCHNORR, 3, 0, 1, 2) + eq_literal(3, b""))
        verified("selected descriptor across cache eviction", code)
        failure = policy_op(PolicyOp.VERIFY, 0, 0x20)
        marker = verified("later SUCCESS overrides failing VERIFY", failure + prefix + b"\xf0")
        if marker.decoded_positions:
            raise ValueError("the structural pass allowed execution before SUCCESS")
        verified("SUCCESS in a single-visit body", static_repeat(1, b"\xf0"))
        verified("SUCCESS in an unselected IF arm", prefix + policy_if(0x11, failure, b"\xf0"))
        verified("four-million-byte program", wide(1, 3_999_995) + b"\xf0" + bytes(3_999_994))
        rejected("over decoded cap", frame_header(4_000_001, 14))
        tag = bytes([OP_DECOMPRESS])
        if execute(tag, b"", framed=False) is not None:
            raise ValueError("a truncated OP_DECOMPRESS envelope reached the SUCCESS scan")
        if execute(failure + tag, b"", framed=False) is None:
            raise ValueError("OP_DECOMPRESS was interpreted outside wire offset zero")
        verified("decoded first-byte SUCCESS", tag)
        for count in (1, 2):
            code = static_repeat(count, read)
            stream = b"x" * count
            framed, stats = execute(frame(code, 14), stream)
            raw, _ = execute(code, stream, framed=False)
            if execution_counters(framed, stats.work) != execution_counters(raw, 0):
                raise ValueError(f"raw and framed REPEAT differ at count {count}")
        rejected("truncated frame after SUCCESS", frame(b"\xf0" + bytes(16384), 14)[:-1])
        rejected("invalid compressed frame after SUCCESS",
                 frame(b"\xf0" + bytes(16384), 14)[:-5] + struct.pack("<I", 1) + b"\x10")
        rejected("truncated instruction", frame(prefix + b"\xc0", 14))
        rejected("operand crosses an IF arm's end", frame(prefix + policy_if(0x11, b"\xc0", move), 14))
        rejected("truncated wide body length", frame(prefix + b"\x51\x00\x00\x01", 14))

        # Many sequential controls should reuse the same bounded stack.
        checked_read = read + eq_literal(1, b"x")
        take_true = policy_if(0x11, checked_read, failure) + static_repeat(2, checked_read)
        take_false = policy_if(0x20, failure, checked_read) + static_repeat(2, checked_read)
        sequential = compare_control("10,000 IFs and 10,000 REPEATs",
                                     (take_true + take_false) * 5_000, b"x" * 30_000)

        # At maximum nesting, check the current ordinal before and after
        # every inner loop and select both kinds of IF arm.
        frame_end = 1 << max(BLOCK_SHIFTS)
        ordinal = read + emit(Op.VERIFY_EQUAL, 1, ITERATION)
        nested, nested_stream = move * 6_000, b""
        for _ in range(16):
            nested = policy_if(0x11, policy_if(0x20, failure, nested), failure)
        extra_if = policy_if(0x11, nested, failure)
        for _ in range(4):
            nested = ordinal + nested + ordinal
            nested = wide(2, len(nested)) + nested
            nested_stream = b"".join(bytes([i]) + nested_stream + bytes([i]) for i in range(2))
        max_depth = compare_control("32 IFs inside 4 wide REPEATs",
                                    move * ((frame_end - 1) // len(move)) + nested, nested_stream)
        exhausted = move
        for _ in range(4):
            exhausted = static_repeat(256, exhausted)
        for shift in BLOCK_SHIFTS:
            rejected("33 nested IFs", frame(extra_if, shift))
            rejected("5 nested REPEATs", frame(wide(2, len(nested)) + nested, shift), nested_stream * 2)
            rejected("nested REPEAT exceeds budget", frame(exhausted, shift))

        # Place a six-byte body across a boundary common to all three
        # frame sizes to measure repeated evictions on one program.
        def padding(length):
            # Two- and three-byte instructions let us hit the exact offset.
            pairs = emit(Op.VERIFY_EQUAL, 0, 0x20) * ((2 * length) % 3)
            return move * ((length - len(pairs)) // len(move)) + pairs

        site_scan = save_site + padding((1 << 14) - 32 - len(save_site)) + policy_const(1, b"x" * 520)
        site_result = execute(frame(site_scan, 14), b"", PROBE_ANNEX)
        # Both frames are compressed. Preflight loads two, then execution,
        # layout and resumed execution load frames 0, 1, 0, 1 respectively.
        if site_result is None or site_result[1].decodes != 6:
            raise ValueError("SIGSITE layout did not visit the trailing operand frame")

        boundary_code = padding(frame_end - 6) + static_repeat(256, move, move) + padding(frame_end - 3)
        boundary_expected = whole_counters(boundary_code, b"")
        boundary_annex = b"\x50" + bytes(1_310_719)
        boundary_results = []
        for shift in BLOCK_SHIFTS:
            tx, result, stats = funded(frame(boundary_code, shift), b"", boundary_annex)
            frame_size = 1 << shift
            expected_decodes = 2 * (len(boundary_code) // frame_size) + 2 * 255
            if execution_counters(result, stats.work) != boundary_expected:
                raise ValueError(f"boundary REPEAT disagreed with the flat verifier at shift {shift}")
            if stats.decodes != expected_decodes or stats.decoded_bytes != expected_decodes * frame_size:
                raise ValueError(f"boundary REPEAT at shift {shift} got {stats.decodes} decodes of "
                                 f"{stats.decoded_bytes} bytes, expected {expected_decodes} of "
                                 f"{expected_decodes * frame_size}")
            boundary_results.append({"frame_bytes": frame_size, "frame_decodes": stats.decodes,
                                     "decoded_on_frame_loads": stats.decoded_bytes, "source_work": stats.work,
                                     "annex_bytes": len(tx.context.annex or b"")})

        def measure_refills():
            # The overlapping match performs a two-byte copy at a time.
            # The two VERIFY_EQUAL instructions in the innermost body
            # land on opposite sides of the cache boundary.
            check = emit(Op.VERIFY_EQUAL, 0, 0x20)

            def record(size, suffix, short_matches):
                if short_matches:
                    # Leave ten final literals, maintaining a multiple of
                    # four matched bytes after the first two literals.
                    matches = (size - len(check) - 10) // 4
                    block = b"\x20" + check + b"\x02\x00" + b"\x00\x02\x00" * (matches - 1)
                    suffix = check * ((10 - len(suffix)) // 2) + suffix
                else:
                    extension = size - len(check) - len(suffix) - 4 - 15
                    runs, remainder = divmod(extension, 255)
                    block = b"\x2f" + check + b"\x02\x00" + b"\xff" * runs + bytes([remainder])
                block += bytes([len(suffix) << 4]) + suffix
                return struct.pack("<I", len(block)) + block

            def measure(shift, outer, inner, short_matches):
                frame_size = 1 << shift
                loop = static_repeat(outer, static_repeat(inner, check, check))
                code = frame_header(2 * frame_size, shift) + record(frame_size, loop[:-2], short_matches)
                code += record(frame_size, check * 3, short_matches)
                probe = b"\x50" + bytes(3_999_499 - len(code))
                tx, expected, stats = funded(code, b"", probe)
                witness = serialize_witness([b"", code, tx.control_block, tx.context.annex])
                weight = 3 * len(tx.serialize()) + len(tx.serialize(witness))
                if not 15_500_000 <= expected.budget_spent <= 16_000_000 or weight > 4_000_000:
                    raise ValueError("refill workload missed the block-scale target")
                if stats.decoded_bytes != 2 * (outer * inner + 1) * frame_size:
                    raise ValueError("refill workload did not replay both frames")
                samples = []
                for _ in range(5):
                    start = perf_counter_ns()
                    result, actual = execute(code, b"", tx.context.annex)
                    samples.append((perf_counter_ns() - start) / 1e6)
                    if result != expected or actual.work != stats.work:
                        raise ValueError("refill workload changed during timing")
                return {"matches": "four_bytes" if short_matches else "one_per_frame",
                        "frame_bytes": frame_size, "transaction_weight": weight,
                        "decoded_on_frame_loads": stats.decoded_bytes, "frame_decodes": stats.decodes,
                        "source_work": stats.work, "work": expected.budget_spent,
                        "median_ms": median(samples)}

            reports = []
            for short_matches, counts in ((False, ((15, 255), (8, 239), (4, 240))),
                                           (True, ((5, 205), (4, 128), (2, 128)))):
                for shift, (outer, inner) in zip(BLOCK_SHIFTS, counts, strict=True):
                    reports.append(measure(shift, outer, inner, short_matches))
            return reports

        profile, chunks, baseline = upstream_fixture(upstream)
        stream = b"".join(chunks)
        program, _, _, loops, _ = compile_query_loop(profile, page_bytes=128, read_loops=True)
        if _scan_success(program, 0, len(program)):
            raise ValueError("Stwo program contains SUCCESS")
        whole = pack(program)
        baseline_tx = spend_for(whole, STACK_LEAF_VERSION)
        expected = vm.execute(whole, [stream], baseline_tx.control_block, sighash_context=baseline_tx.context)
        _, expansion = unpack(whole, expected.budget_spent)
        execution_work = expected.budget_spent - expansion
        hashes = baseline["execution"]["sha256_calls"]
        if expected.hash_calls != hashes:
            raise ValueError("incorrect SHA-256 count for Stwo")

        def save(name, tx, encoded, results):
            items = [stream, encoded, tx.control_block]
            if tx.context.annex is not None:
                items.append(tx.context.annex)
            witness = serialize_witness(items)
            weight = 3 * len(tx.serialize()) + len(tx.serialize(witness))
            report = {"work": results.budget_spent, "left": results.budget_remaining,
                      "transaction_weight": weight, "program_bytes": len(encoded)}
            directory = out / name
            directory.mkdir(parents=True, exist_ok=True)
            (directory / "spend.hex").write_text(tx.serialize(witness).hex() + "\n")
            return directory, report

        whole_dir, whole_report = save("whole_lz", baseline_tx, whole, expected)
        whole_report["execution_work"] = execution_work
        (whole_dir / "report.json").write_text(json.dumps({"regscript": {"budget_spent": expected.budget_spent},
                                                           **whole_report}, indent=2) + "\n")
        continuous = encode(lib.rs_lz4_encode, program, len(program) + len(program) // 255 + 16)
        report = {"whole_lz": whole_report, "whole_16k_program_bytes": len(continuous) + 4,
                  "decoded_bytes": len(program), "wide_loop": loops, "variants": {},
                  "control_flow": {"sequential_positions": sequential, "max_depth_positions": max_depth,
                                   "boundary_repeat": boundary_results}}
        if refill_bench:
            report["block_scale_refills"] = measure_refills()
        for shift in BLOCK_SHIFTS:
            samples = []
            for _ in range(5):
                start = perf_counter_ns()
                encoded = frame(program, shift)
                samples.append((perf_counter_ns() - start) / 1e6)
            unfunded_tx = spend_for(encoded, REGISTER_LEAF)
            natural = serialize_witness([stream, encoded, unfunded_tx.control_block])
            tx, result, stats = funded(encoded, stream)
            if execution_counters(result, stats.work) != execution_counters(expected, expansion):
                raise ValueError("lookback execution counters differ from the Python and C reference")
            name = ("lookback_small", "lookback_medium", "lookback_large")[shift - min(BLOCK_SHIFTS)]
            directory, numbers = save(name, tx, encoded, result)
            numbers.update(frame_bytes=1 << shift, frames=(len(program) + (1 << shift) - 1) >> shift,
                           decoded_on_frame_loads=stats.decoded_bytes, frame_decodes=stats.decodes,
                           source_work=stats.work, execution_work=execution_work,
                           natural_weight=4 * len(unfunded_tx.serialize()) + len(natural) + 2,
                           annex_bytes=len(tx.context.annex or b""), encoder_median_ms=median(samples))
            report["variants"][name] = numbers
            (directory / "report.json").write_text(json.dumps({"regscript": {"budget_spent": result.budget_spent},
                                                                **numbers}, indent=2) + "\n")

        if repeat_tradeoff:
            def compare_framing(code, witness, shift, expected):
                encoded = frame(code, shift)
                tx, result, stats = funded(encoded, witness)
                if execution_counters(result, stats.work) != expected:
                    raise ValueError("framed REPEAT comparison differs from the reference")
                items = [witness, encoded, tx.control_block]
                if tx.context.annex is not None:
                    items.append(tx.context.annex)
                weight = 3 * len(tx.serialize()) + len(tx.serialize(serialize_witness(items)))
                return {"frame_bytes": 1 << shift, "decoded_bytes": len(code), "program_bytes": len(encoded),
                        "transaction_weight": weight, "annex_bytes": len(tx.context.annex or b""),
                        "source_work": stats.work, "execution_work": expected[0],
                        "work": result.budget_spent, "frame_decodes": stats.decodes}

            report["repeat_body_tradeoff"] = {}
            for name, minimum in (("short", 2), ("flat", 257)):
                code, _, _, _, _ = compile_query_loop(profile, page_bytes=128, read_loops=True,
                                                     wide_queries=False, minimum_repeat=minimum)
                if _scan_success(code, 0, len(code)):
                    raise ValueError("Stwo comparison contains SUCCESS")
                counters = whole_counters(code, stream)
                if counters[2] != hashes:
                    raise ValueError("Stwo comparison changed the SHA-256 count")
                report["repeat_body_tradeoff"][name] = [
                    compare_framing(code, stream, shift, counters) for shift in BLOCK_SHIFTS
                ]

            report["repeat_count_tradeoff"] = {}
            for visits, nested in ((256, static_repeat(256, move)),
                                   (65536, static_repeat(256, static_repeat(256, move)))):
                report["repeat_count_tradeoff"][visits] = {
                    name: compare_framing(code, b"", 14, whole_counters(code, b""))
                    for name, code in (("repeat", nested), ("flat", move * visits))
                }

        chosen = max(BLOCK_SHIFTS)
        encoded = frame(program, chosen)
        for name, mutated in altered_streams(profile, chunks):
            rejected(name, encoded, mutated)
        for name, root in zip(("hybrid", "final"), ROOTS, strict=True):
            if root not in program:
                raise ValueError("missing fixed circuit commitment")
            wrong = bytes([root[0] ^ 1]) + root[1:]
            rejected(f"changed {name} circuit commitment", frame(program.replace(root, wrong), chosen), stream)
        if diagnostic is not None:
            fixture = json.loads(diagnostic.read_text())
            if (fixture["hint_layout"] != profile["hint_layout"] or fixture["diagnostic_checks"] != 31_605 or
                [bytes.fromhex(item) for item in fixture["witness"]] != chunks):
                raise ValueError("diagnostic fixture differs from the pinned Stwo proof")
            checked, _, _, _, _ = compile_query_loop(fixture, page_bytes=32, read_loops=True)
            if _scan_success(checked, 0, len(checked)):
                raise ValueError("diagnostic program contains SUCCESS")
            funded(frame(checked, chosen), stream)
            report["native_intermediate_checks"] = fixture["diagnostic_checks"]
        report["decoded_sha256"] = sha256(program).hexdigest()
        (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps(report, indent=2))
    finally:
        vm.close()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--diagnostic", type=Path)
    parser.add_argument("--refill-bench", action="store_true", help="time block-scale overlapping frame refills")
    parser.add_argument("--repeat-tradeoff", action="store_true",
                        help="compare wide, short and unrolled loops at matching frame sizes")
    args = parser.parse_args()
    study = Path(__file__).resolve().parent
    with TemporaryDirectory(prefix="regscript-lookback-") as directory:
        workspace = Path(directory)
        library = build_interpreter(study, workspace, repeat_mode="wide", compressed=True, lookback=True)
        sys.path[:0] = [str(workspace / "demo"), str(workspace / "interpreter"), str(study.parents[1] / "demo")]
        compare(args.upstream, library, args.out, args.diagnostic, args.refill_bench, args.repeat_tradeoff)


if __name__ == "__main__":
    main()
