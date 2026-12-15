"""Compare two bounded storage layouts for the signed Finney-384 verifier.

The LIFO format prefixes the existing instruction body with two (width,
capacity) pairs. Zero width denotes a byte capacity and a u16 length footer.
The history format prefixes a vector of (width, capacity) pairs and the body
length, then appends static routing operands. Every write takes a bank and
every read takes a bank and a zero-based backward distance. All fields are
shortest ULEB128. The experimental format choice is external to these bytes.

Each experiment authenticates the full candidate using the flat Register
leaf commitment, interprets its declarations, and checks a signature over
that commitment.
"""

import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
from runpy import run_path
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "demo"), str(ROOT / "studies/stark")]
import finney384 as curve
from finney_register import PublicTables, program
from finney_spend import TEST_SECRET, VECTOR, _receipt, _signed
from ladder import parse, wire
import register_vm as vm
from routines.compiler import varuint
from routines.reference import Reader
from script_vm import ScriptFailure, witness_size

LIFETIME_THRESHOLD = 6144
ARENA_BYTES = 520_000


@dataclass
class Write:
    stack: str
    width: int
    last_use: int


class Trace(list):
    def __init__(self, name, writes, events):
        super().__init__()
        self.name, self.writes, self.events = name, writes, events
        self.used = self.peak = 0

    def append(self, value):
        number = len(self.writes)
        self.writes.append(Write(self.name, len(value), number))
        self.events.append((True, number))
        super().append((number, value))
        if self.name == "main":
            assert len(value) == 8
        self.used += len(value) + (2 if self.name == "alt" else 0)
        self.peak = max(self.peak, self.used)

    def __getitem__(self, index):
        number, value = super().__getitem__(index)
        self.writes[number].last_use = len(self.writes) - 1
        self.events.append((False, number))
        return value

    def pop(self, index=-1):
        assert index == -1
        _, value = super().pop(index)
        self.used -= len(value) + (2 if self.name == "alt" else 0)
        return value


def encode_histories(code, writes, events):
    # Same lifetime threshold as the Stwo study, measured in intervening writes.
    # Finney's stack indices depend only on loop ordinals. Its conditional
    # scalar-range checks leave both stacks alone, so signing again preserves
    # the order of writes and reads used to build these operands.
    groups = [(w.stack, w.width, w.last_use - i > LIFETIME_THRESHOLD)
              for i, w in enumerate(writes)]
    banks = sorted(set(groups))
    indices = {key: i for i, key in enumerate(banks)}
    counts, capacities = [0] * len(banks), [1] * len(banks)
    positions = [0] * len(writes)
    operands = bytearray()
    for writing, i in events:
        bank = indices[groups[i]]
        operands.extend(varuint(bank))
        if writing:
            counts[bank] += 1
            positions[i] = counts[bank]
        else:
            age = counts[bank] - positions[i]
            capacities[bank] = max(capacities[bank], age + 1)
            operands.extend(varuint(age))
    header = varuint(len(banks))
    for (_, width, _), capacity in zip(banks, capacities, strict=True):
        header.extend(varuint(width) + varuint(capacity))
    return bytes(header + varuint(len(code)) + code + operands)


class Lifo:
    def __init__(self, width, capacity):
        self.width = width
        self.data = bytearray(width * capacity if width else capacity)
        self.end = self.count = 0

    def __len__(self):
        return self.count

    def append(self, value):
        assert not self.width or self.width == len(value)
        end = self.end + len(value)
        next_end = end + (0 if self.width else 2)
        if next_end > len(self.data):
            raise ScriptFailure("declared LIFO exhausted")
        self.data[self.end:end] = value
        if not self.width:
            self.data[end:next_end] = len(value).to_bytes(2, "little")
        self.end = next_end
        self.count += 1

    def __getitem__(self, index):
        assert -self.count <= index < 0
        if self.width:
            start = self.end + index * self.width
            return bytes(self.data[start:start + self.width])
        assert index == -1
        end = self.end - 2
        size = int.from_bytes(self.data[end:self.end], "little")
        return bytes(self.data[end - size:end])

    def pop(self, index=-1):
        assert index == -1
        value = self[index]
        self.end -= len(value) + (0 if self.width else 2)
        self.count -= 1
        return value


class Ring:
    def __init__(self, width, capacity):
        self.width, self.capacity = width, capacity
        self.data = bytearray(width * capacity)
        self.writes = 0

    def slot(self, number):
        start = (number % self.capacity) * self.width
        return slice(start, start + self.width)

    def append(self, value):
        if len(value) != self.width:
            raise ScriptFailure("wrong history width")
        self.data[self.slot(self.writes)] = value
        self.writes += 1

    def read(self, age):
        if age >= min(self.writes, self.capacity):
            raise ScriptFailure("expired history operand")
        return bytes(self.data[self.slot(self.writes - 1 - age)])


class RoutedStack:
    """Supply explicit history operands to the existing flat instruction loop."""

    def __init__(self, reader, banks):
        self.reader, self.banks = reader, banks
        self.count = 0
        self.last = None

    def __len__(self):
        return self.count

    def bank(self):
        bank = self.reader.uint()
        if bank >= len(self.banks):
            raise ScriptFailure("unknown history bank")
        return self.banks[bank]

    def append(self, value):
        self.bank().append(value)
        self.count += 1

    def __getitem__(self, index):
        assert -self.count <= index < 0
        self.last = self.bank().read(self.reader.uint())
        return self.last

    def pop(self, index=-1):
        # TAKE and FROMALT already read the value to charge for its width.
        assert index == -1 and self.count and self.last is not None
        self.count -= 1
        value, self.last = self.last, None
        return value


def execute(candidate, code, layout, tx, stream):
    rd = Reader(candidate)
    if layout == "lifos":
        main_width, main_count = rd.uint(), rd.uint()
        alt_width, alt_bytes = rd.uint(), rd.uint()
        assert main_width == 8 and main_count and alt_width == 0 and alt_bytes
        payload = main_width * main_count + alt_bytes
        assert payload <= ARENA_BYTES
        main, alt = Lifo(main_width, main_count), Lifo(alt_width, alt_bytes)
        start, end = rd.pos, len(candidate)
    else:
        count = rd.uint()
        assert 1 <= count <= 64
        declarations = [(rd.uint(), rd.uint()) for _ in range(count)]
        assert all(1 <= width <= 520 and cap for width, cap in declarations)
        payload = sum(width * cap for width, cap in declarations)
        assert payload <= ARENA_BYTES
        banks = [Ring(width, cap) for width, cap in declarations]
        length = rd.uint()
        start, end = rd.pos, rd.pos + length
        rd.pos = end
        main, alt = RoutedStack(rd, banks), RoutedStack(rd, banks)
    assert candidate[start:end] == code and not vm._scan_success(candidate, start, end)
    leaf = tx.context.authenticate_leaf(candidate, tx.control_block)
    budget = vm.register_work_budget(witness_size([*stream, candidate, tx.control_block]))
    machine = vm._Machine(stream, tx.context, leaf, None, budget, research=False)
    machine.stack, machine.altstack = main, alt
    machine.run(candidate, start, end)
    machine.finish()
    assert layout == "lifos" or rd.pos == len(candidate)
    # Run the original stack rules with the *same* signed message and proof.
    # This comparison includes data-dependent arithmetic and work charges.
    control = vm._Machine(stream, tx.context, leaf, None, budget, research=False)
    control.run(code, 0, len(code))
    control.finish()
    assert (machine.registers, machine.dispatched, machine.calls, machine.blocks, machine.budget) == (
        control.registers, control.dispatched, control.calls, control.blocks, control.budget)
    return payload, machine.dispatched, machine.calls, machine.blocks


def replay(bits, parser, published_decoder):
    tables = PublicTables(curve.public_key(TEST_SECRET), bits)
    code = program(tables)
    tx, message, sig, stream = _signed(tables, code, None)
    receipt = _receipt(tables, code, tx, message, sig, stream)
    if bits == 16:
        assert receipt == json.loads(VECTOR.read_text())
    writes, events = [], []
    main, alt = Trace("main", writes, events), Trace("alt", writes, events)

    class TraceMachine(vm._Machine):
        def __init__(self, *args, **kwargs):
            super().__init__(*args, **kwargs)
            self.stack, self.altstack = main, alt

    with patch.object(vm, "_Machine", TraceMachine):
        control = vm.execute_register(code, stream, tx.control_block, sighash_context=tx.context)
    assert not main and not alt

    def packed_size(raw):
        packed = parse.encode(raw, parser)
        assert wire.decode(packed) == raw
        if published_decoder:
            assert published_decoder(packed) == raw
        return len(packed)

    print(f"{bits}-bit original: {len(code)} raw, {packed_size(code)} ForHALF", flush=True)
    header = varuint(8) + varuint(main.peak // 8) + varuint(0) + varuint(alt.peak)
    for layout, candidate in (("lifos", bytes(header) + code),
                              ("histories", encode_histories(code, writes, events))):
        tx, digest, _, signed = _signed(tables, candidate, None)
        assert digest != message
        payload, dispatches, calls, blocks = execute(candidate, code, layout, tx, signed)
        assert (calls, blocks) == (control.hash_calls, control.hash_compression_blocks)
        # Last scalar byte, then first regular window's first Merkle sibling.
        for offset in (2 * curve.WIDTH - 1, 2 * curve.WIDTH + 1 + 4 * curve.WIDTH + 8 * 32 + 2 * curve.WIDTH):
            damaged = bytearray(signed[0])
            damaged[offset] ^= 1
            with TestCase().assertRaisesRegex(ScriptFailure, "register equality failed"):
                execute(candidate, code, layout, tx, [bytes(damaged)])
        print(f"{bits}-bit {layout}: {len(candidate)} raw, {packed_size(candidate)} ForHALF, "
              f"{payload} data bytes, {dispatches} dispatches, {calls} hashes, {blocks} SHA blocks, "
              f"sha256 {sha256(candidate).hexdigest()}", flush=True)


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--window-bits", type=int, nargs="+", choices=(8, 16), default=[16])
    args.add_argument("--reference-decoder", type=Path, help="optional published s4h_header.py")
    options = args.parse_args()
    published = run_path(str(options.reference_decoder))["decode"] if options.reference_decoder else None
    with TemporaryDirectory() as directory:
        parser = parse.build_parser(directory)
        for bits in options.window_bits:
            replay(bits, parser, published)
