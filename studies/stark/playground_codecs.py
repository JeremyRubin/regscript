"""Compare whole-program codecs on every item in the playground catalog."""
from argparse import ArgumentParser
import csv
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "web" / "wasm"))
from sample_common import assemble_program
from p2mr_transport import WHOLE_LIMIT, encode_program, parse
from register_vm import TICKS_PER_CU, transaction_reservation
from script_vm import compact_size, witness_size


PROFILES = ("4HALF", "Zstd-20", "Zstd-20-32KiB", "Zstd-20-16KiB",
            "LZMA1-192KiB", "LZMA1-16KiB", "Brotli-11", "DEFLATE", "LZ4-HC-12")


def serialized_size(n):
    return len(compact_size(n)) + n


@dataclass(frozen=True)
class Sample:
    name: str
    kind: str
    program: bytes
    witness: int
    spent: int | None = None

    def savings(self, size):
        """Return program and witness bytes saved, retaining raw on ties."""
        n = len(self.program)
        if size >= n:
            return 0, 0
        saved = serialized_size(n) - serialized_size(size)
        physical = self.witness - saved
        if n > 16 * physical:
            return 0, 0
        if self.spent is not None:
            ticks = TICKS_PER_CU * transaction_reservation([(physical, self.program)])
            if ticks < self.spent:
                return 0, 0
        return n - size, saved


def samples(directory):
    def read(name):
        return json.loads((directory / f"{name}.json").read_text())

    for entry in read("examples"):
        name, kind = entry["id"], entry["kind"]
        fixture = read(name)
        if kind == "transaction":
            # Delegation reveals a separate leaf in each input.
            for i, witness in enumerate(fixture["witnesses"]):
                items = list(map(bytes.fromhex, witness))
                yield Sample(f"{name}/{i}", kind, items[-2], witness_size(items))
            continue
        program = (bytes.fromhex(fixture["programHex"]) if "programHex" in fixture
                   else assemble_program(fixture["assembly"]))
        context = fixture.get("context")
        control = bytes.fromhex(context["controlHex"]) if context else bytes(33)
        items = [bytes.fromhex(fixture["streamHex"]), program, control]
        if context and context["annexHex"]:
            items.append(bytes.fromhex(context["annexHex"]))
        physical = witness_size(items)
        spent = None
        if kind in ("signed", "introspection"):
            expected = fixture["expected"]
            spent = expected["spent"]
            ticks = TICKS_PER_CU * transaction_reservation([(physical, program)])
            if physical != expected["witnessBytes"] or ticks != spent + expected["remaining"]:
                raise ValueError(f"{name}: raw witness or budget mismatch")
        elif kind == "scan":
            kind += "-" + fixture["expectedState"]
        yield Sample(name, kind, program, physical, spent)


def measure(benchmark, sample, directory, parser):
    if len(sample.program) > WHOLE_LIMIT:
        raise ValueError(f"{sample.name} needs a page schedule")
    raw, tagged = directory / "program.bin", directory / "item.4h"
    raw.write_bytes(sample.program)
    tagged.write_bytes(encode_program(sample.program, parser))
    result = subprocess.run([benchmark, raw, tagged], stdout=subprocess.PIPE,
                            text=True, check=True)
    rows = list(csv.reader(result.stdout.splitlines()))
    if tuple(row[0] for row in rows) != PROFILES:
        raise ValueError(f"{sample.name}: unexpected benchmark profiles")
    return {name: (int(size), int(ns)) for name, size, ns in rows}


def report(label, cases, results):
    raw = sum(len(s.program) for s in cases)
    physical = sum(s.witness for s in cases)
    print(f"\n{label} ({len(cases)} items, {raw} program bytes, {physical} witness bytes)")
    print("profile         forced_B  used  blocked  item_B  witness_B  saved_B  decode_us")
    for name in PROFILES:
        forced = wins = blocked = saved = decode_ns = 0
        chosen = raw
        for s in cases:
            size, ns = results[s.program][name]
            forced += size
            delta, saving = s.savings(size)
            if delta:
                wins += 1
                chosen -= delta
                saved += saving
                decode_ns += ns
            elif size < len(s.program):
                blocked += 1
        print(f"{name:15} {forced:8} {wins:5} {blocked:8} {chosen:7} {physical - saved:10} "
              f"{saved:8} {decode_ns / 1000:10.2f}")
    best = [max(s.savings(size)[1] for size, _ in results[s.program].values()) for s in cases]
    print(f"Picking per item saves {sum(best)} witness bytes and leaves {best.count(0)} raw.")


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("fixtures", type=Path)
    cli.add_argument("--benchmark", type=Path, default=Path("build/playground_codecs"))
    cli.add_argument("--out", type=Path, default=Path("build/playground-codecs.csv"))
    args = cli.parse_args()
    cases = list(samples(args.fixtures))
    first = {}
    for s in cases:
        first.setdefault(s.program, s)
    with TemporaryDirectory() as tmp:
        parser = parse.build_parser(tmp)
        results = {p: measure(args.benchmark.resolve(), s, Path(tmp), parser)
                   for p, s in first.items()}

    with args.out.open("w", newline="") as output:
        writer = csv.writer(output, lineterminator="\n")
        writer.writerow(["example", "kind", "duplicate_of", "program_bytes", "witness_bytes", *PROFILES])
        for s in cases:
            original = first[s.program]
            writer.writerow([s.name, s.kind, "" if original is s else original.name,
                             len(s.program), s.witness, *(size for size, _ in results[s.program].values())])
    report("Catalog", cases, results)
    report("Distinct programs", list(first.values()), results)
    report("Single-input replays", [s for s in cases if s.spent is not None], results)


if __name__ == "__main__":
    main()
