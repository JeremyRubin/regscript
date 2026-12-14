"""Run the routine and prefix trial in a disposable build of the C verifier."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from shutil import copy, copytree, ignore_patterns
from statistics import median
from subprocess import check_output, run
from tempfile import TemporaryDirectory
import json
import os
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def stage(directory, *, range_loop=False):
    copytree(ROOT / "interpreter", directory,
             ignore=ignore_patterns("build", ".DS_Store", "__pycache__"))
    copy(HERE / "hash_routines_native.inc", directory)
    patches = ["hash_routines_native.patch"]
    if range_loop:
        patches.append("hash_routines_range.patch")
    for filename in patches:
        with (HERE / filename).open("rb") as patch:
            run(["patch", "-s", "-p1"], cwd=directory, stdin=patch, check=True)
    return directory


def build_bench(directory, shared_seed=False, shared_context=False):
    build = "build/normal"
    if shared_seed:
        build += "-seed"
    if shared_context:
        build += "-context"
    binary = build + "/regscript_bench"
    crypto_flags = check_output(["pkg-config", "--cflags", "libcrypto"], text=True).strip()
    cppflags = os.environ.get("CPPFLAGS", "") + " " + crypto_flags
    if shared_seed:
        cppflags += " -DRS_TRIAL_PREFIX_CACHE"
    if shared_context:
        cppflags += " -DRS_TRIAL_CONTEXT_CACHE"
    run(["make", "-s", "-C", str(directory), "BUILD=" + build, "CPPFLAGS=" + cppflags, binary],
        check=True, stdout=sys.stderr)
    return directory / binary


def measure(fixtures, binaries, iterations=256, batches=9):
    if iterations < 1 or batches < 1:
        raise ValueError("positive timing counts required")
    samples = {name: [] for name in fixtures}
    names = list(samples)
    for batch in range(batches):
        start = batch % len(names)
        for name in names[start:] + names[:start]:
            elapsed = int(check_output([str(binaries[name]), str(iterations)], input=fixtures[name]))
            samples[name].append(elapsed / iterations / 1000)
    return {name: {"median_us": round(median(values), 3),
                   "batch_us": [round(value, 3) for value in values]}
            for name, values in samples.items()}


def check_signature_mutations(binary, fixtures):
    for fixture in fixtures.values():
        fields = fixture.splitlines()
        stream = bytes.fromhex(fields[1].decode())
        # Exercise the public signature randomizer and the last Merkle sibling.
        for i in (128, len(stream) - 1):
            changed = stream[:i] + bytes([stream[i] ^ 1]) + stream[i + 1:]
            fields[1] = changed.hex().encode()
            fields[-2:] = [b"reject", b"0"]
            check_output([str(binary), "1"], input=b"\n".join(fields) + b"\n")


def native_bench(fixtures, iterations=256, batches=9, *, cached_names=(), context_names=(),
                 range_loop=False, signature_controls=False):
    """Time supplied interpreter/benchmark.c fixtures, optionally adding cached controls."""
    with TemporaryDirectory() as tmp:
        source = stage(Path(tmp) / "interpreter", range_loop=range_loop)
        binary = build_bench(source)
        if signature_controls:
            check_signature_mutations(binary, fixtures)
        binaries = dict.fromkeys(fixtures, binary)
        timed = dict(fixtures)
        if cached_names:
            cached = build_bench(source, shared_seed=True)
            for name in cached_names:
                key = name + "/shared_seed_provider"
                timed[key] = fixtures[name]
                binaries[key] = cached
        if context_names:
            cached = build_bench(source, shared_context=True)
            for name in context_names:
                key = name + "/shared_context"
                timed[key] = fixtures[name]
                binaries[key] = cached
        return measure(timed, binaries, iterations, batches)


def check_encodings(binary):
    # Compare one and two saved blocks, including both sides of SHA's padding boundary.
    # Every acceptance verifies all 32 digest bytes with an ordinary VM instruction.
    from math import ceil
    for prefix_len in (0, 64, 128):
        for tail_len in (0, 55, 56, 64, 100):
            prefix = bytes(range(prefix_len))
            tail = bytes(range(tail_len))
            def read(register, value):
                return bytes([register, len(value)]) if value else bytes([0xb0 + register, 0x15, 0x20])
            code = (read(0, prefix) + read(1, tail) + bytes.fromhex("22 01 00 83 02 20 01 01 c3 ff 20")
                    + sha256(prefix + tail).digest())
            data = prefix + tail
            # Five dispatches: read twice, prepare, finish, and compare.
            # Each vector of one selector/segment costs 1+1 traversal and 1 hash segment.
            work = 5 + 2 * 3 + prefix_len // 64 + ceil((tail_len + 9) / 64) + 4
            physical = 1 + 1 + len(code) + 1 + len(data) + 2
            remaining = 656 + 4 * physical - work
            fixture = "\n".join((code.hex(), data.hex(), "e9", "", "00" * 32,
                                 "2", "0", "4294967295", "normal", str(remaining), "")).encode()
            check_output([str(binary), "1"], input=fixture)
    # Distinct states with the same absorbed length must hash independently.
    first, second = bytes(64), bytes(range(64))
    message_code = bytes.fromhex("00 40 22 01 00 83 02 20 00 c3 ff 20")
    code = message_code + sha256(first).digest() + message_code + sha256(second).digest()
    data = first + second
    remaining = 656 + 4 * (5 + len(code) + len(data)) - 26
    fixture = "\n".join((code.hex(), data.hex(), "e9", "", "00" * 32,
                         "2", "0", "4294967295", "normal", str(remaining), "")).encode()
    check_output([str(binary), "1"], input=fixture)
    # Malformed contexts and non-block-aligned input must reject normally.
    bad = [bytes.fromhex("00 01 21 01 00"),
           bytes.fromhex("80 20 20 00"), bytes.fromhex("20 00 81 00 00 00"),
           bytes.fromhex("b0 00 28") + bytes(39) + b"\x01" + bytes.fromhex("81 00 20 00")]
    for code in bad:
        data = "00" if code[0] == 0 else ""
        fixture = "\n".join((code.hex(), data, "e9", "", "00" * 32,
                             "2", "0", "4294967295", "reject", "0", "")).encode()
        check_output([str(binary), "1"], input=fixture)


def benchmark_fips(iterations, batches):
    from hash_routines import measurements
    rows, fixtures = measurements()
    cached = ("flat_baseline", "table_baseline", "both_shared_plain")
    contexts = tuple(name for name in ("table_baseline_midstate", "both_guard", "both_inline", "both_shared",
                                   "shared_schedule", "chain_range", "both_range", "range_schedule")
                     if name in fixtures)
    times = native_bench(fixtures, iterations, batches, cached_names=cached,
                         context_names=contexts, range_loop=True, signature_controls=True)
    return {"iterations": iterations, "batches": batches, "programs": rows, "timings": times}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--benchmark", action="store_true", help="time the FIPS compiler variants")
    parser.add_argument("--iterations", type=int, default=256)
    parser.add_argument("--batches", type=int, default=9)
    args = parser.parse_args()
    if args.benchmark:
        print(json.dumps(benchmark_fips(args.iterations, args.batches), indent=2))
    else:
        with TemporaryDirectory() as tmp:
            binary = build_bench(stage(Path(tmp) / "interpreter"))
            check_encodings(binary)
            print("Prefix contexts matched SHA-256 across padding boundaries and rejected malformed inputs.")
