"""Measure packed programs through the resident C verifier with Python receipts."""

import argparse
import csv
from pathlib import Path
from random import Random
from statistics import median
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "demo"))

from fips205_spend import make_p2mr_transaction
from p2mr_transport import encode_program as compress, decode_program
from inline_repeat import compact_size
from register_deque import ARRAY_FLAG, BankOp, CURSOR_UNIT, Cursor, Routine, bank_op, batch, call_routine, deque_program
from register_encoding import (Reduction, constant, digits, hash_segments, join_segments, policy_op, program_slice,
                               load_builtin_curve, reduce_bytes, slice_value, timelock, verify, verify_equal, zeros)
from register_fips205 import static_repeat
from register_policy import PolicyOp, TimelockMode
from register_vm import DEQUE_LEAF_VERSION, PackedMachine, hash_widths, policy_arg


def cases():
    # Keep result registers disjoint from inputs across all visits.
    for op in (PolicyOp.ADD, PolicyOp.SUB, PolicyOp.LT, PolicyOp.NUMEQUAL):
        yield op.name, 8, "register", policy_op(op, 2, 0, 1)
    for name, instruction in (
        ("SIZE", "b2 0b 00"),
        ("MUL", "b2 b3 00 01"), ("MULADD", "b2 0c 03 00 01 00 01"),
        ("IF", "53 00 00 00"), ("SIGHASH", "d2 00"),
    ):
        yield name, 8, "register", bytes.fromhex(instruction)
    for n in (0, 1, 8, 32, 35, 64, 128, 256, 520):
        for source, a, b in (("register", 0, 1), ("memory", 64, 65)):
            for mode in Reduction:
                yield mode.name, n, source, reduce_bytes(mode, 2, a, b, 8, broadcast=False)
                yield mode.name + "_literal", n, source, reduce_bytes(mode, 2, a, 15, 8, broadcast=True)
            for op in (PolicyOp.EQUAL, PolicyOp.XOR, PolicyOp.AND, PolicyOp.OR,
                       PolicyOp.BOOLAND, PolicyOp.BOOLOR):
                yield op.name, n, source, policy_op(op, 2, a, b)
            for op in (PolicyOp.NOT, PolicyOp.BYTEREV, PolicyOp.INVERT, PolicyOp.MOVE):
                yield op.name, n, source, policy_op(op, 2, a)
            yield "HASH", n, source, hash_segments(2, 32, a)
            # Exercise vector traversal at the same output width as unary MOVE.
            yield "JOIN", n, source, join_segments(2, a, zeros(0))
        yield "BREAD", n, "memory", bytes.fromhex("b2 40 00")
        yield "BWRITE", n, "memory", bytes.fromhex("b0 a6 00 00")


def supplemental_cases():
    yield "SIZE_PROGRAM", 8, "program", bytes.fromhex("b2 0b 0f")
    yield "SPECSTR", 8, "literal", bytes.fromhex("22 ff 00")
    yield "VERIFY", 8, "register", bytes.fromhex("52 00")
    yield "PACKCOMPACT", 8, "register", bytes.fromhex("b2 2c 00")
    yield "COUNT", 8, "memory", bytes.fromhex("b2 90")
    for fmt, label in enumerate(("scriptnum", "ule", "ube")):
        for source, src in (("register", 0), ("memory", 64)):
            yield "PACK_" + label, 8, source, bytes([0xb2, 0x2e, src, fmt])
            yield "UNPACK_" + label, 8, source, bytes([0xb2, 0x2d, src, fmt])
    for n in (1, 8, 35, 64, 128, 255, 520):
        yield "SLICE_PROGRAM", n, "program", program_slice(2, 0, n)
        if n <= 255:
            yield "SLICE_BYTES", n, "register", slice_value(2, 0, 0, n, byte_units=True)
        yield "SLICE_BITS", n, "register", slice_value(2, 0, 1, min(255, 8*n - 1))
        for source, src in (("register", 0), ("memory", 64)):
            yield "DIGITS", n, source, digits(2, src, 0, 8, min(n, 64))
            yield "VERIFY_EQUAL", n, source, verify_equal(0, src)
            yield "NOT_ZERO", n, source, bytes([0xb2, 10, src])
        # Pair each insertion with a removal to keep occupancy constant.
        yield "PUSH_POP", n, "memory", bytes.fromhex("b0 60 b2 70")
        yield "PUSHFRONT_POPFRONT", n, "memory", bytes.fromhex("b0 a2 40 b2 80")


def stream_cases():
    for n in (1, 8, 35, 64, 128, 252, 253, 255, 520):
        value = bytes(i % 256 for i in range(n))
        if n < 256:
            yield "READ", n, "stream", bytes([2, n]), value
        yield "ARG", n, "stream", policy_arg(2), compact_size(n) + value
        yield "WRITE", n, "memory", bank_op(BankOp.WRITE, 0, 0)
    yield "LOAD32", 4, "stream", policy_op(PolicyOp.LOAD32, 2), bytes(4)
    for value in (252, 253, 65536, 2**32):
        data = compact_size(value)
        yield "LOADCOMPACT", len(data), "stream", policy_op(PolicyOp.LOADCOMPACT, 2), data
    yield "JOIN_BITS", 8, "register", bytes([0x42, 0, zeros(8), 0, 8])
    yield "LOADCURVE", 1, "literal", load_builtin_curve(0)
    yield "TIMELOCK", 0, "literal", timelock(TimelockMode.ABS_HEIGHT, zeros(0))
    yield "CALL_SIZE", 8, "register", call_routine(0), b"", (Routine(bytes.fromhex("b2 0b 00")),)


def measure(binary, name, n, source, instruction, stream_item=b"", routines=(), *, samples):
    data = bytes((i * 37 + 5) % 256 for i in range(n))
    if name == "NOT_ZERO":
        data = bytes(n)
    setup = constant(0, data) + constant(1, data[::-1])
    if source == "memory":
        setup += bytes.fromhex("b1 60 b0 60")
    body = static_repeat(256, instruction * 16)
    code = deque_program([], setup + body, routines=routines, contribution=1_000_000)
    stream = stream_item * 4096
    visits = 8192 if name in ("PUSH_POP", "PUSHFRONT_POPFRONT", "CALL_SIZE") else 4096
    return time_program(binary, name, n, source, code, stream, visits + 3 + 2 * (source == "memory"),
                        samples=samples)


def policy_cases():
    """Separate full truth scans from early exits and vary the common prefix."""
    def loop(op, label, a, b=None):
        setup = constant(0, a)
        if b is None:
            instruction = verify(0) if op == PolicyOp.VERIFY else policy_op(op, 2, 0)
        else:
            setup += constant(1, b)
            instruction = policy_op(op, 2, 0, 1)
        body = static_repeat(256, instruction * 16)
        code = deque_program([], setup + body, contribution=1_000_000)
        return op.name, len(a), label, code, b"", 4096 + 2 + (b is not None)

    for n in (8, 511, 520):
        zero = bytes(n)
        last = zero[:-1] + b"\x80"
        data = bytes((i * 37 + 5) % 256 for i in range(n))
        yield loop(PolicyOp.NOT, "zero", zero)
        yield loop(PolicyOp.VERIFY, "last", last)
        yield loop(PolicyOp.BOOLOR, "zero", zero, zero)
        yield loop(PolicyOp.BOOLAND, "last", last, last)
        yield loop(PolicyOp.BOOLAND, "first", data, data)
        second = b"\0" + data[1:]
        yield loop(PolicyOp.BOOLAND, "second", second, second)
        for op in (PolicyOp.XOR, PolicyOp.AND, PolicyOp.OR):
            yield loop(op, "equal-width", data, data[::-1])
            if n == 520:
                yield loop(op, "one-byte-right", data, data[:1])
                yield loop(op, "511-byte-right", data, data[9:])
        for op in (PolicyOp.INVERT, PolicyOp.BYTEREV):
            yield loop(op, "register", data)


def traversal_cases():
    """Calculate ticks independently from the BIP, including directory work."""
    def units(n):
        return (n + 7) // 8

    def blocks(n):
        return (n + 9 + 63) // 64

    def loop(name, size, source, body, ticks, stream=b"", dispatches=1):
        code = deque_program([], static_repeat(256, body), contribution=1_000_000)
        total = units(len(code)) + 1 + units(len(body)) + 256 * ticks
        return name, size, source, code, stream * 256, 1 + 256 * dispatches, total

    for n in (0, 1, 8, 9, 64, 128, 252):
        yield loop("CONST", n, "literal", constant(2, bytes(n)), 1 + units(n))

    # Larger constants exceed the one-byte REPEAT body length.
    for n in (253, 520):
        code = deque_program([], constant(2, bytes(n)) * 64, contribution=1_000_000)
        yield "CONST", n, "unrolled", code, b"", 64, units(len(code)) + 64 * (1 + units(n))

    for count in (1, 7, 8, 9, 32, 64):
        # One byte per segment. Group reads consume all pushes every visit.
        for grouped in (False, True):
            setup = join_segments(15, 0x10) * count if grouped else b""
            selectors = [0x7f + count] if grouped else [0x10] * count
            pushes = count if grouped else 0
            source = "group" if grouped else "scalar"
            common = pushes + 1 + units(len(selectors)) + units(count)
            yield loop("HASH", count, source, setup + hash_segments(2, 32, *selectors),
                       common + blocks(count) + units(count), dispatches=1 + pushes)
            join = join_segments(2, *selectors)
            ticks = 1 if not grouped and count == 1 else common + units(count)
            yield loop("JOIN", count, source, setup + join, ticks, dispatches=1 + pushes)

    for rounds in (0, 1, 15, 255):
        for count in (0, 8, 62):
            body = bytes([0xe2, zeros(16), 0x10, rounds, hash_widths(1, 16), count] + [0x10] * count)
            ticks = (2 + 2 * units(count) + units(count + 2) + rounds * blocks(count + 17)
                     + units(max(0, rounds - 1) * count))
            yield loop("CHAIN", count, f"rounds={rounds}", body, ticks)

    for depth in (0, 1, 9, 127):
        for leaf in (0, 1):
            body = bytes([0x72, zeros(32), 0x10, 128 * leaf + depth, hash_widths(8, 16), zeros(16)])
            ticks = 2 + units(2 + depth) + (depth + leaf) * (blocks(32 + 16 + 32) + 1)
            yield loop("PATH", depth * 16, "leaf" if leaf else "node", body, ticks, bytes(depth * 16))

    for arity in (0, 1, 8, 15):
        for cursors in (0, 1, 15, 255):
            values = [Cursor(i % cursors) if cursors else bytes(8) for i in range(arity)]
            calls = batch([(0, values)])
            schedule = static_repeat(256, calls)
            # One full fixed-width array supplies every cursor at age zero.
            layout = [(ARRAY_FLAG + 8 + cursors * CURSOR_UNIT, 1)]
            code = deque_program(layout, schedule, routines=[Routine(bytes.fromhex("b0 0b 00"), arity)],
                                 contribution=1_000_000)
            ticks = units(len(code)) + 2 + 1 + units(len(calls)) + 256 * (3 + 2 * arity)
            yield "BATCH", 8 * arity, f"cursors={cursors}", code, b"", 769, ticks


def arena_cases():
    """Touch every fixed-width cell before comparing indexed read orders."""
    # Keep the long-form age histogram identical in all three programs.
    sequential = list(range(1000))
    shuffled = sequential.copy()
    Random(0).shuffle(shuffled)
    hot = [0 if i < 128 else 128 for i in sequential]
    for width in (1, 8, 64, 128, 256, 520):
        setup = constant(0, bytes([0x55]) * width)
        writes = b"".join(bank_op(BankOp.BWRITE, 0, 0, literal_age=i) for i in sequential)
        for order, ages in (("hot", hot), ("sequential", sequential), ("shuffled", shuffled)):
            reads = b"".join(bank_op(BankOp.READ, 0, 1, literal_age=i) for i in ages)
            code = deque_program([(ARRAY_FLAG + width, 1000)], setup + writes + reads * 4,
                                 contribution=1_000_000)
            ticks = (len(code) + 7) // 8 + 1 + 5001 * (1 + (width + 7) // 8)
            yield "BWRITE_BREAD", width, order, code, b"", 5001, ticks


def time_program(binary, name, n, source, code, stream, dispatches, expected_ticks=None, *, samples):
    tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
    leaf = tx.context.authenticate_leaf(code, tx.control_block)
    vm = PackedMachine([stream], tx.context, leaf, None, 4_000_000, research=False)
    vm.execute(code)
    if vm.dispatched != dispatches:
        raise AssertionError("unexpected dispatch count")
    ticks = 4_000_000 - vm.budget
    if expected_ticks is not None and ticks != expected_ticks:
        raise AssertionError(f"{name} {n} {source}: spent {ticks}, expected {expected_ticks}")
    fixture = "\n".join((code.hex(), stream.hex(), tx.control_block.hex(), "", bytes(32).hex(),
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
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--policy", action="store_true", help="compare truth scans and byte operations")
    group.add_argument("--arena", action="store_true", help="compare hot, sequential and shuffled cell reads")
    group.add_argument("--traversal", action="store_true", help="measure vectors, indexed hashes and batches")
    group.add_argument("--stream", action="store_true", help="measure stream reads, writes and control")
    group.add_argument("--supplement", action="store_true", help="measure packing, slices and queue operations")
    args = parser.parse_args()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("op", "bytes", "source", "raw", "compact", "dispatches", "ticks",
                     "ns_per_spend", "ns_per_dispatch", "ns_per_tick"))
    if args.policy:
        suite, benchmark = policy_cases, time_program
    elif args.arena:
        suite, benchmark = arena_cases, time_program
    elif args.traversal:
        suite, benchmark = traversal_cases, time_program
    else:
        suite = stream_cases if args.stream else supplemental_cases if args.supplement else cases
        benchmark = measure
    for case in suite():
        writer.writerow(benchmark(args.binary, *case, samples=args.samples))
