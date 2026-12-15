"""Paired native timings of 4M normalized preflight and authenticated verification."""
from argparse import ArgumentParser
from contextlib import ExitStack, closing
import ctypes as C
from itertools import permutations
import json
import os
from pathlib import Path
import platform
import shlex
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns, thread_time_ns

from count import observed
from fixture import ROOT, load_fixtures, stwo_fixture

sys.path.insert(0, str(ROOT / "interpreter"))
from conformance import Authenticate, Differential, Parts, Result, Sighash, Span, Verifier

HERE = Path(__file__).resolve().parent
LIMIT = 4_000_000
# Set aside space for a block header, coinbase and block-level framing.
BLOCK_OVERHEAD_WU = 4000


class Context(C.Structure):
    _fields_ = [("root", Span), ("sigmsg", Span), ("leaf", C.c_uint8 * 32)]


def build_host(folder):
    path = folder / "bench-host.so"
    flags = shlex.split(subprocess.check_output(["pkg-config", "--cflags", "--libs", "libcrypto"], text=True))
    subprocess.run([*shlex.split(os.environ.get("CC", "cc")), "-O2", "-std=c11", "-Wall", "-Wextra",
                    "-Werror", "-fPIC", "-shared", "-I", str(ROOT / "interpreter"),
                    str(HERE / "bench_host.c"), *flags, "-o", str(path)], check=True)
    lib = C.CDLL(str(path))
    lib.study_verify_batch.argtypes = [C.c_void_p, C.c_void_p, C.POINTER(Verifier), Parts,
                                       C.POINTER(Result), C.c_uint]
    lib.study_verify_batch.restype = C.c_bool
    lib.study_scan_batch.argtypes = [C.c_void_p, Span, C.c_uint32, C.c_uint]
    lib.study_scan_batch.restype = C.c_bool
    return lib


def normalized_cost(lib, code):
    scan = lib.study_normalized
    scan.restype = C.c_bool
    scan.argtypes = [C.c_void_p, C.c_size_t, C.POINTER(C.c_uint32)]
    cost = C.c_uint32()
    if not scan(code, len(code), C.byref(cost)):
        raise ValueError("normalized preflight rejected fixture")
    return cost.value


def timer(run):
    wall, cpu = perf_counter_ns(), thread_time_ns()
    if not run():
        raise ValueError("native verification receipt or scan count changed during timing")
    return (perf_counter_ns() - wall) / 1e6, (thread_time_ns() - cpu) / 1e6


def check_fixture(fixture, machines, host, batches):
    tx = fixture.tx
    expected = observed(fixture.program, fixture.stream, tx.context, tx.control_block)
    items = (Span * 3)(*map(Span.of, (fixture.stream, fixture.program, tx.control_block)))
    cost = normalized_cost(machines["candidate"].lib, fixture.program)
    scan = machines["candidate"].lib.study_normalized
    assert expected["total"] <= cost <= LIMIT
    count = min(LIMIT // cost, (LIMIT - BLOCK_OVERHEAD_WU) // fixture.weight())
    if count == 0:
        raise ValueError("fixture does not fit in the benchmark block")
    contexts, services, receipts = {}, {}, {}
    for mode, vm in machines.items():
        ctx = Context(Span.of(tx.output_program), Span.of(tx.context.sigmsg()))
        contexts[mode] = ctx
        services[mode] = Verifier(C.cast(C.pointer(ctx), C.c_void_p), tx.context.version,
                tx.context.lock_time, int.from_bytes(tx.context.input_sequence, "little"),
                Authenticate(("study_authenticate", host)), Sighash(("study_sighash", host)),
                vm.digest, vm.chain, vm.domain, vm.schnorr)
        result = Result()
        verify = vm.lib.rs_verify
        assert verify(vm.workspace, C.byref(services[mode]), items, 3, C.byref(result))
        assert result.dispatches == fixture.dispatches == expected["dispatches"]
        for index, invalid in ((0, fixture.stream[:-1]), (1, fixture.program[:-1])):
            changed = (Span * 3)(*items)
            changed[index] = Span.of(invalid)
            assert not verify(vm.workspace, C.byref(services[mode]), changed, 3, None)
            assert vm.lib.rs_workspace_error(vm.workspace) == 0
        receipts[mode] = result
    base, candidate = receipts["baseline"], receipts["candidate"]
    assert (base.hash_calls, base.hash_blocks) == (candidate.hash_calls, candidate.hash_blocks)
    assert base.spent == fixture.work
    # The timed fixtures implement their proof/signature checks in script and
    # perform no native EC opcode checks. The candidate retains EC-only debits.
    assert candidate.spent == 0

    def verify(mode):
        vm = machines[mode]
        return host.study_verify_batch(vm.lib.rs_verify, vm.workspace, C.byref(services[mode]),
                                       items, C.byref(receipts[mode]), count)

    # Keep clock overhead negligible even on the smallest programs.
    scan_repeats = max(count, min(16_384, 4_000_000 // len(fixture.program)))

    def preflight():
        return host.study_scan_batch(scan, items[1], cost, scan_repeats)

    runs = {"baseline": lambda: verify("baseline"), "candidate": lambda: verify("candidate"),
            "preflight": preflight}
    samples = {mode: [] for mode in runs}
    orders = list(permutations(runs))
    for run in runs.values():
        assert run()
    for batch in range(batches):
        for mode in orders[batch % len(orders)]:
            wall, cpu = timer(runs[mode])
            divisor = scan_repeats if mode == "preflight" else count
            samples[mode].append(dict(wall_ms=wall / divisor, cpu_ms=cpu / divisor))
    wall = {mode: median(r["wall_ms"] for r in rows) for mode, rows in samples.items()}
    return dict(program_bytes=len(fixture.program), program_item_bytes=fixture.item_bytes,
                transaction_weight=fixture.weight(), reserved=cost, observed=expected,
                published_work=base.spent, candidate_ec_work=candidate.spent,
                group_inputs=count, median_ms=wall, scan_iterations_per_batch=scan_repeats,
                group_median_ms={mode: wall[mode] * count for mode in machines},
                paired_median_delta_pct=median(100 * (c["wall_ms"] / b["wall_ms"] - 1)
                                               for c, b in zip(samples["candidate"], samples["baseline"])),
                samples=samples)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--baseline-library", type=Path, default=ROOT / "build/normalized-ops/baseline.so")
    p.add_argument("--candidate-library", type=Path, default=ROOT / "build/normalized-ops/candidate.so")
    p.add_argument("--stwo-dir", type=Path, default=ROOT / "build/unified-deque/final-proof")
    p.add_argument("--stwo-plain-dir", type=Path, help="include a matched plain-call Stwo replay directory")
    p.add_argument("--finney-file", type=Path, help="cached blocks-fused.bin; otherwise derive the test-key tables")
    p.add_argument("--batches", type=int, default=12, help="use a multiple of six for balanced timing order")
    p.add_argument("--reverse", action="store_true", help="reverse fixture order for a replication run")
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    if not __debug__ or args.batches <= 0:
        p.error("use a positive batch count and run with Python assertions enabled")
    priority = "default"
    if sys.platform == "darwin":
        # Request the same foreground QoS used in the prior native comparison.
        if C.CDLL(None).pthread_set_qos_class_self_np(0x19, 0) == 0:
            priority = "user_initiated"
    report = dict(machine=platform.machine(), os=platform.platform(), qos=priority,
                  cc=subprocess.check_output([*shlex.split(os.environ.get("CC", "cc")), "--version"],
                                             text=True).splitlines()[0],
                  libcrypto=subprocess.check_output(["pkg-config", "--modversion", "libcrypto"],
                                                    text=True).strip(),
                  batches=args.batches, block_limit=LIMIT, reserved_block_weight=BLOCK_OVERHEAD_WU,
                  fixtures={})
    with TemporaryDirectory() as temp, ExitStack() as stack:
        host = build_host(Path(temp))
        machines = {name: stack.enter_context(closing(Differential(path, True, True)))
                    for name, path in (("baseline", args.baseline_library), ("candidate", args.candidate_library))}
        fixtures = list(load_fixtures(args.stwo_dir, args.finney_file))
        if args.stwo_plain_dir:
            fixtures.append(stwo_fixture(args.stwo_plain_dir, "plain_call"))
        if args.reverse:
            fixtures.reverse()
        for fixture in fixtures:
            report["fixtures"][fixture.name] = check_fixture(fixture, machines, host, args.batches)
    text = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
