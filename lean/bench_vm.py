"""Compare the extracted Lean VM with handwritten C or a saved native baseline."""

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
from register_encoding import TxField, hash_segments, loadpath, tapbranch, txget, verify_equal
from register_fips205 import ITERATION, byte, emit, static_repeat
from register_deque import BankOp, CURSOR_UNIT, Cursor, Routine, bank_op, batch, call_routine, deque_program
from register_vm import Op, DEQUE_LEAF_VERSION, hash_widths
from policy_samples import samples as policy_samples
from wct_samples import samples as wct_samples


def call_batch_bank():
    # Explicitly position the cursor on the older byte at each visit.
    push = emit(Op.READ, 0, 1) + bank_op(BankOp.PUSH, 0, 0)
    checks = verify_equal(0, b"a") + verify_equal(1, b"b")
    schedule = static_repeat(2, batch([(1, [Cursor(0, 1, absolute=True), Cursor(0, -1)])]))
    return deque_program([(1 + CURSOR_UNIT, 2)], call_routine(0) * 2 + schedule,
                         routines=[Routine(push), Routine(checks, 2)])


def hash_chain_path():
    siblings = bytes.fromhex("1020304050607080")
    width = hash_widths(1, 4)

    def digest(message):
        return sha256(message).digest()[:4]

    node = digest(bytes([6]))
    for counter in (1, 2):
        node = digest(bytes([9, counter]) + node)
    node = digest(bytes([9, 0, 1]) + node)
    node = digest(bytes([9, 1, 0]) + siblings[:4] + node)
    root = digest(bytes([9, 2, 0]) + node + siblings[4:])
    merkle = (hash_segments(0, 4, byte(6))
              + emit(Op.CHAIN, 1, 0, byte(1), 3, width, 1, byte(9))
              + emit(Op.PATH, 2, byte(9), byte(1), 128 + 2, width, 1)
              + verify_equal(2, root))
    return deque_program([], merkle), siblings


def authenticated_path():
    # A one-sibling control block. The expected root comes from the witness
    # so that checking it does not put a circular commitment in the leaf.
    body = (txget(0, TxField.INPUT_LEAFHASH, byte(0)) + loadpath(0, byte(0))
            + tapbranch(1, 0, 0, byte(1)) + emit(Op.READ, 2, 32) + verify_equal(1, 2))
    program = deque_program([(32, 128)], body)
    tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION)
    return signed_sample({}, program, tx.output_program, tx, 27)


def workloads():
    read_index = emit(Op.READ, 0, 1) + emit(Op.VERIFY_EQUAL, 0, ITERATION)
    nested = static_repeat(16, static_repeat(8, read_index))
    preimage = bytes(32)
    hashlock = (emit(Op.READ, 0, 32) + hash_segments(0, 4, 0)
                + verify_equal(0, sha256(preimage).digest()[:4]))
    for name, body, stream, work in (
        ("nested-ordinals", nested, bytes(range(8)) * 16, 420),
        ("hashlock", hashlock, preimage, 10),
    ):
        program = deque_program([], body)
        tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION)
        yield name, signed_sample({}, program, stream, tx, work)
    yield "signed-key-hash", next(s for name, s in policy_samples() if name == "signed-key-hash")
    signed = dict(wct_samples())
    yield "shrincs-stateful", signed["shrincs-stateful"]
    yield "shrincs-stateless", signed["shrincs-stateless"]
    yield "slh-dsa-128s", signed["fips"]


def encode(case, reject=False, *, marker=False):
    ctx = case["context"]
    expected = case["expected"]
    outcome = "reject" if reject else "success" if marker else "normal"
    fields = (case["programHex"], case["streamHex"], ctx["controlHex"], ctx["annexHex"],
              expected["sighashHex"], ctx["version"], ctx["lockTime"], ctx["sequence"],
              outcome, 0 if reject else expected["remaining"])
    return ("\n".join(map(str, fields)) + "\n").encode("ascii")


def encode_transaction(case, *, reject=False, marker=False, script=None, ticks=None):
    ctx, expected = case["context"], case["expected"]
    fields = [ctx["outpointHex"], int(ctx["inputAmount"]).to_bytes(8, "little").hex(),
              ctx["spentScriptHex"] if script is None else script, ctx["outputHex"],
              expected["spent"] + expected["remaining"] if ticks is None else ticks]
    for field in ("spent", "dispatches", "hashCalls", "hashBlocks"):
        fields.append(0 if reject else expected[field])
    return encode(case, reject=reject, marker=marker) + ("\n".join(map(str, fields)) + "\n").encode("ascii")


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
    parser.add_argument("--baseline", type=Path, metavar="EXECUTABLE",
                        help="compare the current Lean VM with a saved benchmark executable")
    args = parser.parse_args()

    subprocess.run(["lake", "build", "regscript_bench"], cwd=LEAN, check=True, stdout=sys.stderr)
    current = LEAN / ".lake/build/bin/regscript_bench"
    if args.baseline:
        binaries = [args.baseline.resolve(), current]
        labels = ("Baseline", "Tuned")
    else:
        subprocess.run(["make", "bench"], cwd=ROOT / "interpreter", check=True, stdout=sys.stderr)
        c_build = ROOT / "interpreter" / os.environ.get("BUILD", "build")
        binaries = [current, c_build / "regscript_bench"]
        labels = ("Lean→C", "C")
    cases = dict(workloads())

    # Mutating the last authentication node should fail at the final root comparison.
    slh = cases["slh-dsa-128s"]
    stream = bytearray.fromhex(slh["streamHex"])
    stream[-1] ^= 1
    rejected = encode({**slh, "streamHex": stream.hex()}, reject=True)
    # Standalone drivers only have a fixed sighash and no TXGET callback.
    unbound = encode(authenticated_path(), reject=True)
    for binary in binaries:
        measure(binary, rejected, 1)
        measure(binary, unbound, 1)

    print(f"Median microseconds per verification across {args.samples} batches "
          f"(target {args.target_ms} ms). Both drivers rejected the mutated SLH signature.")
    first, second = labels
    print(f"{'Workload':<18} {'Work':>5} {first + ' reps':>13} {second + ' reps':>10} "
          f"{first + ' µs':>13} {second + ' µs':>10} {'Ratio':>8}")
    for name, case in cases.items():
        counts, times = compare(case, binaries, args.samples, args.target_ms * 1_000_000)
        first_us, second_us = map(median, times)
        print(f"{name:<18} {case['expected']['spent']:5} {counts[0]:13} {counts[1]:10} "
              f"{first_us:13.3f} {second_us:10.3f} {first_us / second_us:7.2f}×", flush=True)


if __name__ == "__main__":
    main()
