"""Measure scalar operand decoding on validated ALU instruction streams."""

from argparse import ArgumentParser
from array import array
from itertools import product
from pathlib import Path
from random import Random
from statistics import median
import subprocess
from tempfile import TemporaryDirectory

from alu import NAMES, TABLE, direct, grouped, ungroup
from packing import BANKS, SCALARS
from study import HERE, operands, signed, sites
from register_policy import PolicyOp


def build(directory):
    # Pack the operation ID and the two selector group numbers into 16 bits.
    words = [0xffff if entry is None else (entry[0] << 8) | (entry[1] << 4) | entry[2]
             for entry in TABLE]
    (directory / "alu_table.inc").write_text(",".join(map(str, words)) + "\n")
    binary = directory / "alu_bench"
    subprocess.run(["clang", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-pedantic",
                    "-I", directory, HERE / "alu_bench.c", "-o", binary], check=True)
    return binary


def encode(rows, layout):
    stream, expected = bytearray(), array("I")
    for name, dst, a, b in rows:
        mode = NAMES.index(name)
        if layout == "wide":
            mode = int(PolicyOp[name])
            stream.extend((0xb0 | dst, mode, a, b))
        elif layout == "four":
            stream.extend((0x80 | dst, a | ((mode & 1) << 7), b | ((mode >> 1) << 7)))
        elif layout == "grouped":
            code = grouped(name, dst, a, b)
            stream.extend(code)
            _, a, b = ungroup(*code[1:])
        else:
            stream.extend(direct(name, dst, a, b))
        expected.append((mode << 24) | (dst << 16) | (a << 8) | b)
    return stream, expected.tobytes()


def measure(binary, rows, *, check_only=False, paired=False):
    path = binary.with_name("instructions.bin")
    layouts = ("grouped",) if paired else ("wide", "four", "grouped", "direct")
    for layout in layouts:
        selected = [row for row in rows if row[0] in NAMES[:4]] if layout == "four" else rows
        if not selected:
            continue
        stream, expected = encode(selected, layout)
        path.write_bytes(stream)
        # Both grouped decoders consume the same file, including operand order.
        engines = ("grouped", "calculated") if layout == "grouped" else (layout,)
        for engine in engines:
            actual = subprocess.check_output([binary, engine, path, "dump"])
            if actual != expected:
                raise ValueError(f"{engine} disagrees with Python")
        if check_only:
            continue
        samples = {engine: [] for engine in engines}
        for i in range(6 if paired else 1):
            for engine in (engines[::-1] if i % 2 else engines):
                result = subprocess.check_output([binary, engine, path], text=True).strip()
                if not paired:
                    print(result)
                    continue
                fields = dict(field.split("=") for field in result.split())
                samples[engine].append(float(fields["ns_per_op"]))
        if paired:
            for engine, values in samples.items():
                print(f"{engine:10s} {len(rows):6} ops  {median(values):.3f} ns/op  {values}")


def exhaustive(selectors=SCALARS):
    rows = [(name, (a + b) % 16, a, b) for name, a, b in product(NAMES, selectors, selectors)]
    Random(0).shuffle(rows)
    return rows


def corpus(programs):
    return [(op, raw[0] & 15, *operands(op, raw))
            for instructions in sites(programs) for op, _, raw in instructions if op in NAMES]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="*", help="additional decoded program files")
    parser.add_argument("--compare-groups", action="store_true",
                        help="compare lookup and arithmetic on identical streams in alternating order")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        exe = build(Path(tmp))
        print("Shuffled selector pairs")
        measure(exe, exhaustive(), paired=args.compare_groups)
        if args.compare_groups:
            print("Shuffled bank pairs")
            measure(exe, exhaustive(BANKS), paired=True)
        print("Signed examples")
        measure(exe, corpus(signed()), paired=args.compare_groups)
        for file in args.files:
            print(file)
            measure(exe, corpus([file.read_bytes()]), paired=args.compare_groups)
