"""Compare native verifier execution on identical authenticated 0xda fixtures."""
import argparse
import os
from statistics import median
import subprocess

from bench_vm import LEAN, ROOT, encode, positive
from policy_samples import samples as policy_samples
from wct_samples import samples as wct_samples


def elapsed(command, data, count):
    binary, *options = command
    return int(subprocess.check_output([binary, str(count), *options], input=data))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=positive, default=7)
    parser.add_argument("--target-ms", type=positive, default=150)
    backend = parser.add_mutually_exclusive_group()
    backend.add_argument("--nano-raw", action="store_true", help="time the closed scalar program on original spend inputs")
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
    elif args.nano_hash:
        nano_mode = "--nano-hash"
    elif args.nano_frame:
        nano_mode = "--nano-frame"
    modes = [(lean, "--transaction", nano_mode), (lean, "--transaction"), (native, "--transaction")]
    cases = dict(policy_samples())
    cases.update(wct_samples())
    label = {"--nano": "Integrated Nano", "--nano-raw": "Scalar Nano",
             "--nano-frame": "Partial Nano", "--nano-hash": "Nano SHA"}[nano_mode]
    print(f"| Spend | {label} (µs) | Base (µs) | Regular C (µs) | Nano/Base | Base/C | Nano/C |")
    print("| --- | ---: | ---: | ---: | ---: | ---: | ---: |")
    for name in ("signed-key-hash", "shrincs-stateful", "fips"):
        case = cases[name]
        ctx = case["context"]
        expected = case["expected"]
        fields = [ctx["outpointHex"], int(ctx["inputAmount"]).to_bytes(8, "little").hex(),
                  ctx["spentScriptHex"], ctx["outputHex"], str(expected["spent"] + expected["remaining"])]
        data = encode(case) + ("\n".join(fields) + "\n").encode("ascii")
        changed = bytearray.fromhex(ctx["spentScriptHex"])
        changed[-1] ^= 1
        wrong_root = fields.copy()
        wrong_root[2] = changed.hex()
        short = fields.copy()
        short[-1] = str(expected["spent"] - 1)
        for command in modes:
            for invalid in (wrong_root, short):
                elapsed(command, encode(case, reject=True) +
                        ("\n".join(invalid) + "\n").encode("ascii"), 1)
        counts = []
        times = [[] for _ in modes]
        for command in modes:
            count = 1
            while True:
                ns = elapsed(command, data, count)
                if ns >= args.target_ms * 100000:
                    break
                count *= 4
            counts.append(max(1, round(count * args.target_ms * 1000000 / ns)))
        for sample in range(args.samples):
            for offset in range(len(modes)):
                i = (sample + offset) % len(modes)
                times[i].append(elapsed(modes[i], data, counts[i]) / counts[i] / 1000)
        nano, base, regular = map(median, times)
        print(f"| {name} | {nano:,.2f} | {base:,.2f} | {regular:,.2f} | "
              f"{nano/base:.2f}× | {base/regular:.2f}× | {nano/regular:.2f}× |", flush=True)


if __name__ == "__main__":
    main()
