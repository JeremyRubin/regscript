"""Time full native transaction verification against the signed Python examples."""

import argparse
import csv
from itertools import chain
from pathlib import Path
from statistics import median
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "lean"))
sys.path.insert(0, str(ROOT / "studies"))

from bench_vm import encode_transaction
from program_sizes import lightning, policy, introspection, signatures, wct


def replay(binary, name, case, samples):
    fixture = encode_transaction(case)

    def run(count, *args):
        return int(subprocess.check_output(
            [binary, str(count), "--transaction", *args], input=fixture))

    first = median(run(1, "--single-pass") for _ in range(samples))
    count = max(1, min(1024, round(10_000_000 / max(1, first))))
    warm = median(run(count) for _ in range(samples)) / count
    ticks = case["expected"]["spent"]
    return (name, ticks, count, round(first), round(warm), round(first / ticks, 3), round(warm / ticks, 3))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--samples", type=int, default=5)
    args = parser.parse_args()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("example", "ticks", "iterations", "first_ns", "warm_ns",
                     "first_ns_per_tick", "warm_ns_per_tick"))
    for name, case in chain(lightning(), policy(), introspection(), signatures(), wct()):
        writer.writerow(replay(args.binary, name, case, args.samples))


if __name__ == "__main__":
    main()
