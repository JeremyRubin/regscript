"""Measure scalar operand decoding on validated ALU instruction streams."""

from argparse import ArgumentParser
from array import array
from itertools import product
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory

from alu import NAMES, TABLE, direct, grouped, ungroup
from packing import SCALARS
from study import HERE, signed, sites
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
        if layout == "current":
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


def measure(binary, rows, *, check_only=False):
    path = binary.with_name("instructions.bin")
    for layout in ("current", "four", "grouped", "direct"):
        selected = [row for row in rows if row[0] in NAMES[:4]] if layout == "four" else rows
        if not selected:
            continue
        stream, expected = encode(selected, layout)
        path.write_bytes(stream)
        cmd = [binary, layout, path]
        actual = subprocess.check_output([*cmd, "dump"])
        if actual != expected:
            raise ValueError(f"{layout} disagrees with Python")
        if not check_only:
            print(subprocess.check_output(cmd, text=True).strip())


def exhaustive():
    rows = [(name, (a + b) % 16, a, b) for name, a, b in product(NAMES, SCALARS, SCALARS)]
    Random(0).shuffle(rows)
    return rows


def corpus(programs):
    return [(op, raw[0] & 15, raw[2], raw[3])
            for instructions in sites(programs) for op, _, raw in instructions if op in NAMES]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="*", help="additional decoded program files")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        exe = build(Path(tmp))
        print("Shuffled selector pairs")
        measure(exe, exhaustive())
        print("Signed examples")
        measure(exe, corpus(signed()))
        for file in args.files:
            print(file)
            measure(exe, corpus([file.read_bytes()]))
