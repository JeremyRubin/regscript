"""Compare native verifier execution on identical authenticated 0xda fixtures."""
import argparse
import os
from statistics import median
import subprocess

from bench_vm import LEAN, ROOT, authenticated_path, call_batch_bank, encode_transaction, hash_chain_path, positive
from fips205_spend import make_p2mr_transaction
from register_deque import deque_program
from register_fips205 import emit
from register_vm import DEQUE_LEAF_VERSION, Op
from sample_common import signed_sample
from policy_samples import samples as policy_samples
from wct_samples import samples as wct_samples


def elapsed(command, data, count, timeout):
    binary, *options = command
    return int(subprocess.check_output([binary, str(count), *options], input=data, timeout=timeout))


def calibrate(command, data, invalid, target_ms, timeout):
    count = 1
    ns = elapsed(command, data, count, timeout)
    for request in invalid:
        elapsed(command, request, 1, timeout)
    while ns < target_ms * 100000:
        count *= 4
        ns = elapsed(command, data, count, timeout)
    return max(1, round(count * target_ms * 1000000 / ns))


def ratio(a, b):
    return f"{a/b:.2f}×" if a is not None and b is not None else "—"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sampling = parser.add_mutually_exclusive_group()
    sampling.add_argument("--samples", type=positive, default=7)
    sampling.add_argument("--single-pass", action="store_true",
                          help="time one receipt-checked spend per mode, without warmup or calibration")
    parser.add_argument("--target-ms", type=positive, default=150)
    parser.add_argument("--timeout-seconds", type=positive,
                        help="time limit per benchmark process, including receipt checks and setup")
    spends = ("empty-main", "early-success", "read-byte", "call-batch-bank", "hash-chain-path", "tapbranch",
              "signed-key-hash", "wots-05", "shrincs-stateful", "shrincs-stateless",
              "fips", "fips-reconstructed")
    parser.add_argument("--spend", choices=spends, action="append", help="measure only the selected spend (repeatable)")
    backend = parser.add_mutually_exclusive_group()
    backend.add_argument("--nano-packed", action="store_true", help="time the packed witness evaluator")
    backend.add_argument("--nano-raw", action="store_true", help="time the active scalar witness circuit")
    backend.add_argument("--nano-hash", action="store_true", help="time only the Nano SHA substitution")
    backend.add_argument("--nano-frame", action="store_true",
                        help="include Nano frame dispatch, integer digits and commitment comparison")
    args = parser.parse_args()
    subprocess.run(["lake", "build", "regscript_bench"], cwd=LEAN, check=True)
    subprocess.run(["make", "bench"], cwd=ROOT / "interpreter", check=True)
    lean = LEAN / ".lake/build/bin/regscript_bench"
    native = ROOT / "interpreter" / os.environ.get("BUILD", "build") / "regscript_bench"
    nano_mode = "--nano"
    if args.nano_raw:
        nano_mode = "--nano-raw"
    elif args.nano_packed:
        nano_mode = "--nano-packed"
    elif args.nano_hash:
        nano_mode = "--nano-hash"
    elif args.nano_frame:
        nano_mode = "--nano-frame"
    modes = [(lean, "--transaction", nano_mode), (lean, "--transaction"), (native, "--transaction")]
    samples = 1 if args.single_pass else args.samples
    if args.single_pass:
        modes = [(*command, "--single-pass") for command in modes]
    cases = dict(policy_samples())
    cases.update(wct_samples())
    for name, code, stream, spent in [("empty-main", b"", b"", 1),
                                      ("early-success", bytes([0xf0]), b"", 1),
                                      ("read-byte", emit(Op.READ, 0, 1), b"Z", 2)]:
        program = deque_program([], code)
        tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
        cases[name] = signed_sample({}, program, stream, tx, spent,
                                    allow_no_dispatch=name in ("empty-main", "early-success"))
    program = call_batch_bank()
    tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
    cases["call-batch-bank"] = signed_sample({}, program, b"ab", tx, None)
    program, stream = hash_chain_path()
    tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
    cases["hash-chain-path"] = signed_sample({}, program, stream, tx, 27)
    cases["tapbranch"] = authenticated_path()
    label = {"--nano": "Integrated Nano", "--nano-raw": "Scalar Nano",
             "--nano-packed": "Packed Nano",
             "--nano-frame": "Partial Nano", "--nano-hash": "Nano SHA"}[nano_mode]
    print(f"| Spend | {label} (µs) | Base (µs) | Regular C (µs) | Nano/Base | Base/C | Nano/C |")
    print("| --- | ---: | ---: | ---: | ---: | ---: | ---: |")
    for name in args.spend or spends:
        case = cases[name]
        ctx = case["context"]
        expected = case["expected"]
        data = encode_transaction(case, marker=name == "early-success")
        changed = bytearray.fromhex(ctx["spentScriptHex"])
        changed[-1] ^= 1
        invalid = [encode_transaction(case, reject=True, script=changed.hex()),
                   encode_transaction(case, reject=True, ticks=expected["spent"] - 1)]
        counts = []
        times = [[] for _ in modes]
        for command in modes:
            if args.single_pass:
                counts.append(1)
                continue
            try:
                counts.append(calibrate(command, data, invalid, args.target_ms, args.timeout_seconds))
            except subprocess.TimeoutExpired:
                counts.append(None)
        for sample in range(samples):
            for offset in range(len(modes)):
                i = (sample + offset) % len(modes)
                if counts[i] is None:
                    continue
                try:
                    ns = elapsed(modes[i], data, counts[i], args.timeout_seconds)
                    times[i].append(ns / counts[i] / 1000)
                except subprocess.TimeoutExpired:
                    counts[i] = None
        values = [median(t) if len(t) == samples else None for t in times]
        cells = [f"{v:,.2f}" if v is not None else f"{args.timeout_seconds} s process limit" for v in values]
        nano, base, regular = values
        print(f"| {name} | {' | '.join(cells)} | {ratio(nano,base)} | {ratio(base,regular)} | "
              f"{ratio(nano,regular)} |", flush=True)


if __name__ == "__main__":
    main()
