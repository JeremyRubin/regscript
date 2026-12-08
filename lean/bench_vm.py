"""Compare native code from Lean's C backend with the reference C interpreter."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
from statistics import median
import subprocess
import sys

LEAN = Path(__file__).resolve().parent
ROOT = LEAN.parent
sys.path.insert(0, str(ROOT / "web" / "wasm"))

from sample_common import signed_sample
from fips205_spend import make_p2mr_transaction
from register_fips205 import ITERATION, LITERAL, emit, static_repeat
from register_vm import Op, STACK_LEAF_VERSION
from policy_samples import samples as policy_samples
from wct_samples import samples as wct_samples


def workloads():
    read_index = emit(Op.READ, 0, 1) + emit(Op.VERIFY_EQUAL, 0, ITERATION)
    nested = static_repeat(16, static_repeat(8, read_index))
    preimage = bytes(32)
    hashlock = (emit(Op.READ, 0, 32) + emit(Op.HASH, 0, 4, 1, 0) +
                emit(Op.VERIFY_EQUAL, 0, LITERAL, 4, *sha256(preimage).digest()[:4]))
    for name, program, stream, work in (
        ("nested-ordinals", nested, bytes(range(8)) * 16, 418),
        ("hashlock", hashlock, preimage, 8),
    ):
        tx = make_p2mr_transaction(program, leaf_version=STACK_LEAF_VERSION)
        yield name, signed_sample({}, program, stream, tx, work)
    yield "signed-key-hash", next(s for name, s in policy_samples() if name == "signed-key-hash")
    yield "slh-dsa-128s", next(s for name, s in wct_samples() if name == "fips")


def encode(case, reject=False):
    ctx = case["context"]
    expected = case["expected"]
    fields = (case["programHex"], case["streamHex"], ctx["controlHex"], ctx["annexHex"],
              expected["sighashHex"], ctx["version"], ctx["lockTime"], ctx["sequence"],
              "reject" if reject else "normal", 0 if reject else expected["remaining"])
    return ("\n".join(map(str, fields)) + "\n").encode("ascii")


def measure(binary, fixture, iterations):
    elapsed = subprocess.check_output([binary, str(iterations)], input=fixture)
    return int(elapsed)


def calibrate(binary, fixture, target_ns):
    iterations = 1
    while True:
        elapsed = measure(binary, fixture, iterations)
        if elapsed >= target_ns // 8:
            return max(1, round(iterations * target_ns / elapsed))
        iterations *= 8


def compare(case, binaries, samples, target_ns):
    fixture = encode(case)
    counts = [calibrate(binary, fixture, target_ns) for binary in binaries]
    times = [[], []]
    for sample in range(samples):
        for index in ((0, 1) if sample % 2 == 0 else (1, 0)):
            ns = measure(binaries[index], fixture, counts[index])
            times[index].append(ns / counts[index] / 1000)
    return counts, times


def positive(text):
    value = int(text)
    if value <= 0:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=positive, default=7, help="timed batches per binary and case")
    parser.add_argument("--target-ms", type=positive, default=200, help="target duration per batch")
    args = parser.parse_args()

    subprocess.run(["lake", "build", "regscript_bench"], cwd=LEAN, check=True, stdout=sys.stderr)
    subprocess.run(["make", "bench"], cwd=ROOT / "interpreter", check=True, stdout=sys.stderr)
    c_build = ROOT / "interpreter" / os.environ.get("BUILD", "build")
    binaries = [LEAN / ".lake/build/bin/regscript_bench", c_build / "regscript_bench"]
    cases = dict(workloads())

    # Mutating the last authentication node should fail at the final root comparison.
    slh = cases["slh-dsa-128s"]
    stream = bytearray.fromhex(slh["streamHex"])
    stream[-1] ^= 1
    rejected = encode({**slh, "streamHex": stream.hex()}, reject=True)
    for binary in binaries:
        measure(binary, rejected, 1)

    print(f"Median microseconds per verification across {args.samples} batches "
          f"(target {args.target_ms} ms). Both drivers rejected the mutated SLH signature.")
    print(f"{'Workload':<18} {'Work':>5} {'Lean reps':>10} {'C reps':>10} "
          f"{'Lean→C µs':>12} {'C µs':>10} {'Ratio':>8}")
    for name, case in cases.items():
        counts, times = compare(case, binaries, args.samples, args.target_ms * 1_000_000)
        lean, reference = map(median, times)
        print(f"{name:<18} {case['expected']['spent']:5} {counts[0]:10} {counts[1]:10} "
              f"{lean:12.3f} {reference:10.3f} {lean / reference:7.1f}×", flush=True)


if __name__ == "__main__":
    main()
