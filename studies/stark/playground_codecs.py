"""Compare whole-program codecs on every item in the playground catalog."""
from argparse import ArgumentParser
import csv
from dataclasses import dataclass
import json
from pathlib import Path
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

WEB = Path(__file__).resolve().parents[2] / "web"
sys.path[:0] = [str(WEB / "wasm"), str(WEB / "equivalents")]
from sample_common import assemble_program
from sizes import gsr_program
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
    expected_4half: int | None = None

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


def gsr_samples(directory, entry, fixture, kind):
    name = entry["id"]
    program = gsr_program((directory.parent / "equivalents" / f"{name}.gsr").read_text())
    sizes = entry["sizes"][1]
    if kind == "transaction":
        # The site totals both delegation inputs. Each reveals the same GSR
        # script but retains its own arguments and control block.
        witnesses = []
        for witness in fixture["witnesses"]:
            items = list(map(bytes.fromhex, witness))
            items[-2] = program
            witnesses.append(witness_size(items))
    else:
        witnesses = [len(program) + sizes["framing"] + sizes["witnessData"]]

    count = len(witnesses)
    tagged, remainder = divmod(sizes["taggedProgram"], count)
    delta = serialized_size(tagged) - serialized_size(len(program))
    if (remainder or count * len(program) != sizes["script"] or sum(witnesses) != sizes["witness"]
            or sum(witnesses) + count * delta != sizes["taggedWitness"]):
        raise ValueError(f"{name}: inconsistent GSR script or witness sizes")
    for i, physical in enumerate(witnesses):
        label = f"{name}/{i}" if count > 1 else name
        yield Sample(label, kind, program, physical, expected_4half=tagged)


def samples(directory, *, gsr=False):
    def read(name):
        return json.loads((directory / f"{name}.json").read_text())

    for entry in read("examples"):
        name, kind = entry["id"], entry["kind"]
        if gsr and entry.get("regscriptOnly"):
            continue
        fixture = read(name)
        if kind == "scan":
            kind += "-" + fixture["expectedState"]
        if gsr:
            yield from gsr_samples(directory, entry, fixture, kind)
            continue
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
        yield Sample(name, kind, program, physical, spent)


@dataclass(frozen=True)
class Measurement:
    size: int
    encode_ns: int
    decode_ns: int


def measure(benchmark, sample, directory, parser):
    if len(sample.program) > WHOLE_LIMIT:
        raise ValueError(f"{sample.name} needs a page schedule")
    raw, tagged = directory / "program.bin", directory / "item.4h"
    raw.write_bytes(sample.program)
    # The draft encoder drives a compiled parser from Python. Time the
    # complete encoder call, excluding compilation and benchmark file I/O.
    item = encode_program(sample.program, parser)
    times = []
    for _ in range(9):
        start = perf_counter_ns()
        encoded = encode_program(sample.program, parser)
        times.append(perf_counter_ns() - start)
        if encoded != item:
            raise ValueError(f"{sample.name}: inconsistent 4HALF encoding")
    tagged.write_bytes(item)
    result = subprocess.run([benchmark, raw, tagged], stdout=subprocess.PIPE,
                            text=True, check=True)
    rows = list(csv.reader(result.stdout.splitlines()))
    if tuple(row[0] for row in rows) != PROFILES:
        raise ValueError(f"{sample.name}: unexpected benchmark profiles")
    return {name: Measurement(int(size), median(times) if name == "4HALF" else int(encode), int(decode))
            for name, size, encode, decode in rows}


def report(label, cases, results):
    raw = sum(len(s.program) for s in cases)
    physical = sum(s.witness for s in cases)
    print(f"\n{label} ({len(cases)} items, {raw} program bytes, {physical} witness bytes)")
    print("profile         forced_B  used  blocked  item_B  witness_B  saved_B  used_us"
          "  enc_us/item  dec_us/item  dec_MB/s")
    for name in PROFILES:
        forced = wins = blocked = saved = used_ns = 0
        encode_ns = decode_ns = 0
        chosen = raw
        for s in cases:
            m = results[s.program][name]
            forced += m.size
            encode_ns += m.encode_ns
            decode_ns += m.decode_ns
            delta, saving = s.savings(m.size)
            if delta:
                wins += 1
                chosen -= delta
                saved += saving
                used_ns += m.decode_ns
            elif m.size < len(s.program):
                blocked += 1
        print(f"{name:15} {forced:8} {wins:5} {blocked:8} {chosen:7} {physical - saved:10} "
              f"{saved:8} {used_ns / 1000:8.2f} {encode_ns / len(cases) / 1000:12.3f} "
              f"{decode_ns / len(cases) / 1000:12.4f} {raw * 1000 / decode_ns:9.1f}")
    best = [max(s.savings(m.size)[1] for m in results[s.program].values()) for s in cases]
    print(f"Picking per item saves {sum(best)} witness bytes and leaves {best.count(0)} raw.")


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("fixtures", type=Path)
    cli.add_argument("--benchmark", type=Path, default=Path("build/playground_codecs"))
    cli.add_argument("--gsr", action="store_true", help="use GSR equivalents from a built site's wasm directory")
    cli.add_argument("--out", type=Path)
    cli.add_argument("--timings", type=Path)
    args = cli.parse_args()
    prefix = "gsr" if args.gsr else "playground"
    out = args.out or Path(f"build/{prefix}-codecs.csv")
    timings = args.timings or Path(f"build/{prefix}-timings.csv")
    cases = list(samples(args.fixtures, gsr=args.gsr))
    first = {}
    for s in cases:
        first.setdefault(s.program, s)
    with TemporaryDirectory() as tmp:
        parser = parse.build_parser(tmp)
        results = {p: measure(args.benchmark.resolve(), s, Path(tmp), parser)
                   for p, s in first.items()}

    for s in cases:
        if s.expected_4half is not None and results[s.program]["4HALF"].size != s.expected_4half:
            raise ValueError(f"{s.name}: 4HALF size differs from the built catalog")

    with out.open("w", newline="") as output:
        writer = csv.writer(output, lineterminator="\n")
        writer.writerow(["example", "kind", "duplicate_of", "program_bytes", "witness_bytes", *PROFILES])
        for s in cases:
            original = first[s.program]
            writer.writerow([s.name, s.kind, "" if original is s else original.name,
                             len(s.program), s.witness, *(m.size for m in results[s.program].values())])
    with timings.open("w", newline="") as output:
        writer = csv.writer(output, lineterminator="\n")
        writer.writerow(["example", "program_bytes", "measurement", *PROFILES])
        for program, s in first.items():
            values = results[program].values()
            writer.writerow([s.name, len(program), "encode_ns", *(m.encode_ns for m in values)])
            writer.writerow([s.name, len(program), "decode_ns", *(m.decode_ns for m in values)])
    report("Catalog", cases, results)
    report("Distinct programs", list(first.values()), results)
    signed = [s for s in cases if s.kind in ("signed", "introspection")]
    report("Single-input projections" if args.gsr else "Single-input replays", signed, results)


if __name__ == "__main__":
    main()
