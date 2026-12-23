"""Measure packed programs through the resident C verifier with Python receipts."""

import argparse
import csv
from pathlib import Path
from statistics import median
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "demo"))

from fips205_spend import make_p2mr_transaction
from p2mr_transport import encode_program as compress, decode_program
from register_deque import encode_program
from register_encoding import Reduction, constant, hash_segments, reduce_bytes
from register_fips205 import static_repeat
from register_vm import DEQUE_LEAF_VERSION, PackedMachine


def cases():
    # Keep result registers disjoint from inputs across all visits.
    for name, instruction in (
        ("SIZE", "b2 0b 00"), ("ADD", "b2 04 00 01"), ("SUB", "b2 05 00 01"),
        ("MUL", "b2 b3 00 01"), ("MULADD", "b2 0c 03 00 01 00 01"),
        ("LT", "b2 07 00 01"), ("NUMEQUAL", "b2 06 00 01"),
        ("IF", "53 00 00 00"), ("SIGHASH", "d2 00"),
    ):
        yield name, 8, "register", bytes.fromhex(instruction)
    for n in (0, 1, 8, 32, 35, 64, 128, 256, 520):
        for source, a, b in (("register", 0, 1), ("memory", 64, 65)):
            for mode in Reduction:
                yield mode.name, n, source, reduce_bytes(mode, 2, a, b, 8, broadcast=False)
                yield mode.name + "_literal", n, source, reduce_bytes(mode, 2, a, 15, 8, broadcast=True)
            for name, opcode in (("EQUAL", 2), ("XOR", 37), ("AND", 38), ("OR", 39),
                                 ("BOOLAND", 8), ("BOOLOR", 9)):
                yield name, n, source, bytes([0xb2, opcode, a, b])
            for name, opcode in (("NOT", 10), ("BYTEREV", 41), ("INVERT", 40), ("MOVE", 21)):
                yield name, n, source, bytes([0xb2, opcode, a])
            yield "HASH", n, source, hash_segments(2, 32, a)
            yield "JOIN", n, source, bytes([0x62, 1, a])
        yield "BREAD", n, "memory", bytes.fromhex("b2 40 00")
        yield "BWRITE", n, "memory", bytes.fromhex("b0 a6 00 00")


def measure(binary, name, n, source, instruction, samples):
    data = bytes((i * 37 + 5) % 256 for i in range(n))
    setup = constant(0, data) + constant(1, data[::-1])
    if source == "memory":
        setup += bytes.fromhex("b1 60 b0 60")
    body = static_repeat(256, instruction * 16)
    code = encode_program([], setup + body, contribution=1_000_000)
    tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
    leaf = tx.context.authenticate_leaf(code, tx.control_block)
    vm = PackedMachine([b""], tx.context, leaf, None, 4_000_000, research=False)
    vm.execute(code)
    if vm.dispatched != 4099 + 2 * (source == "memory"):
        raise AssertionError("unexpected dispatch count")
    ticks = 4_000_000 - vm.budget
    fixture = "\n".join((code.hex(), "", tx.control_block.hex(), "", bytes(32).hex(),
                         "2", "0", "0", "normal", str(vm.budget), "")).encode()
    item = compress(code)
    if item is not None and decode_program(item, len(code)) != code:
        raise AssertionError("compact round trip failed")
    iterations = 8
    times = [int(subprocess.check_output([binary, str(iterations)], input=fixture)) / iterations
             for _ in range(samples)]
    ns = median(times)
    return (name, n, source, len(code), len(item) if item else "", vm.dispatched, ticks,
            round(ns, 2), round(ns / vm.dispatched, 2), round(ns / ticks, 3))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--samples", type=int, default=5)
    args = parser.parse_args()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("op", "bytes", "source", "raw", "compact", "dispatches", "ticks",
                     "ns_per_spend", "ns_per_dispatch", "ns_per_tick"))
    for case in cases():
        writer.writerow(measure(args.binary, *case, args.samples))
