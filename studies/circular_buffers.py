"""Compare retained circular history with the stack operands in the example suite."""

from collections import Counter
from dataclasses import dataclass, field
from functools import partial
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import csv
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / path) for path in ("demo", "web/wasm", "studies/stark")]
import hash_routines
import introspection_samples
import lightning_samples
import policy_samples
import register_vm as vm
import signature_samples
import wct_samples
from fips205_spend import make_p2mr_transaction
from flat_history_layout import flat_history_layout
from ladder import parse, wire
from routines.compiler import varuint

STACK_OPS = {vm.PolicyOp.DEPTH, vm.PolicyOp.PEEK, vm.PolicyOp.TAKE,
             vm.PolicyOp.TOALT, vm.PolicyOp.FROMALT}


class ObservedStack(list):
    """Tag each write so equal byte strings cannot hide a stale suffix read."""

    def __init__(self):
        super().__init__()
        self.writes = 0
        self.peak = 0
        self.widths = set()
        self.max_group = 0
        self.stale_groups = 0

    def append(self, value):
        self.writes += 1
        self.widths.add(len(value))
        super().append((self.writes, value))
        self.peak = max(self.peak, len(self))

    def __getitem__(self, index):
        selected = super().__getitem__(index)
        if isinstance(index, slice):
            assert index.stop is None and index.step is None and index.start < 0
            count = len(selected)
            self.max_group = max(self.max_group, count)
            first = self.writes - count + 1
            if any(serial != first + i for i, (serial, _) in enumerate(selected)):
                self.stale_groups += 1
            return [value for _, value in selected]
        return selected[1]

    def pop(self, index=-1):
        return super().pop(index)[1]


class History:
    def __init__(self, width, capacity):
        self.width = width
        self.capacity = capacity
        self.data = bytearray(width * capacity)
        self.count = 0

    def __len__(self):
        return min(self.count, self.capacity)

    def append(self, value):
        assert self.capacity and len(value) == self.width
        start = (self.count % self.capacity) * self.width
        self.data[start:start + self.width] = value
        self.count += 1

    def __getitem__(self, index):
        assert isinstance(index, slice) and index.stop is None and index.step is None
        assert 1 <= -index.start <= len(self)
        result = []
        for i in range(self.count + index.start, self.count):
            start = (i % self.capacity) * self.width
            result.append(bytes(self.data[start:start + self.width]))
        return result

    def __delitem__(self, index):
        # The released VM asks for deletion after it fetches a vector. In the
        # trial the cursor still identifies the most recently produced value.
        pass


class BoundedStack:
    """Fixed-stride slots with a length prefix only when widths differ."""

    def __init__(self, widths, capacity):
        self.width = max(widths, default=0)
        self.prefix = (1 if self.width < 256 else 2) if len(widths) > 1 else 0
        self.stride = self.width + self.prefix
        self.capacity = capacity
        self.data = bytearray(self.stride * capacity)
        self.count = 0

    def __len__(self):
        return self.count

    def append(self, value):
        size = len(value)
        assert self.count < self.capacity
        assert size <= self.width and (self.prefix or size == self.width)
        at = self.count * self.stride
        if self.prefix:
            self.data[at:at + self.prefix] = size.to_bytes(self.prefix, "little")
            at += self.prefix
        self.data[at:at + size] = value
        self.count += 1

    def __getitem__(self, index):
        if isinstance(index, slice):
            return [self[i] for i in range(*index.indices(self.count))]
        slot = self.count + index if index < 0 else index
        assert 0 <= slot < self.count
        at = slot * self.stride
        size = self.width
        if self.prefix:
            size = int.from_bytes(self.data[at:at + self.prefix], "little")
            at += self.prefix
        return bytes(self.data[at:at + size])

    def __delitem__(self, index):
        assert index.stop is None and index.step is None and -self.count <= index.start < 0
        self.count += index.start

    def pop(self, index=-1):
        value = self[index]
        slot = self.count + index if index < 0 else index
        for i in range(slot, self.count - 1):
            at = i * self.stride
            self.data[at:at + self.stride] = self.data[at + self.stride:at + 2 * self.stride]
        self.count -= 1
        return value


def observe(engine, run):
    observed = []
    operations = Counter()

    class Machine(engine._Machine):
        def __init__(self, *args, **kwargs):
            super().__init__(*args, **kwargs)
            self.stack = ObservedStack()
            self.altstack = ObservedStack()
            observed.append((self.stack, self.altstack))

        def policy_value(self, kind, *args):
            if kind in STACK_OPS:
                operations[vm.PolicyOp(kind).name] += 1
            return super().policy_value(kind, *args)

    with patch.object(engine, "_Machine", Machine):
        result = run()
    (main, alt), = observed
    return result, main, alt, operations


def replay_stacks(engine, run, main, alt):
    class Machine(engine._Machine):
        def __init__(self, *args, **kwargs):
            super().__init__(*args, **kwargs)
            self.stack, self.altstack = main, alt

    with patch.object(engine, "_Machine", Machine):
        return run()


def replay_history(engine, run, width, capacity):
    class Machine(engine._Machine):
        def __init__(self, *args, **kwargs):
            super().__init__(*args, **kwargs)
            self.stack = History(width, capacity)

        def policy_value(self, kind, *args):
            assert kind not in STACK_OPS
            return super().policy_value(kind, *args)

        def finish(self):
            self.stack = ()  # History can retain values at program exit.
            super().finish()

    with patch.object(engine, "_Machine", Machine):
        return run()


def catalog():
    # The fixture generators build the actual transaction, including signed
    # outputs and annexes. Capture those inputs before exporting to JSON.
    for module in (signature_samples, wct_samples, policy_samples,
                   lightning_samples, introspection_samples):
        def collect(record, program, stream, tx, work):
            inputs.append((program, stream, tx))
            return checked(record, program, stream, tx, work)

        inputs = []
        checked = module.signed_sample
        with patch.object(module, "signed_sample", collect):
            for name, _ in module.samples():
                program, stream, tx = inputs.pop()
                yield name, program, stream, tx
        assert not inputs
    stream = b"bitcoin"
    code = introspection_samples.assemble(
        f"READ r0 7;\nHASH r1 32 r0;\nVERIFY_EQUAL r1 0x{sha256(stream).hexdigest()};")
    yield "hashlock", code, stream, make_p2mr_transaction(code, leaf_version=vm.STACK_LEAF_VERSION)


def body_result(program, stream, tx):
    return vm.execute_register(program, [stream], tx.control_block,
                               sighash_context=tx.context, annex=tx.context.annex)


@dataclass
class LeafLayout:
    main_widths: set = field(default_factory=set)
    alt_widths: set = field(default_factory=set)
    main_peak: int = 0
    alt_peak: int = 0
    max_group: int = 0
    indexed: bool = False

    def include(self, main, alt, ops):
        self.main_widths.update(main.widths)
        self.alt_widths.update(alt.widths)
        self.main_peak = max(self.main_peak, main.peak)
        self.alt_peak = max(self.alt_peak, alt.peak)
        self.max_group = max(self.max_group, main.max_group)
        self.indexed |= bool(ops or main.stale_groups)


def measure(cases, encoder):
    def compressed(code):
        packed = parse.encode(code, encoder)
        assert wire.decode(packed) == code
        return len(packed)

    records = []
    layouts = {}
    for name, program, engine, run, flat in cases:
        expected, stack, alt, ops = observe(engine, run)
        records.append((name, program, engine, run, flat, expected, stack, ops))
        # A declaration belongs to the leaf and applies even on a branch
        # that performs no writes. Merge observations of identical programs.
        layouts.setdefault(program, LeafLayout()).include(stack, alt, ops)

    for name, program, engine, run, flat, expected, stack, ops in records:
        layout = layouts[program]
        row = dict(example=name, raw=len(program), four_h=compressed(program),
                   writes=stack.writes, stale_groups=stack.stale_groups,
                   stack_ops=" ".join(f"{op}={count}" for op, count in sorted(ops.items())),
                   inferred_history="")
        if layout.indexed or len(layout.main_widths) > 1:
            main = BoundedStack(layout.main_widths, layout.main_peak)
            alternate = BoundedStack(layout.alt_widths, layout.alt_peak)
            assert replay_stacks(engine, run, main, alternate) == expected
            mode = 4 * main.width + 2 * bool(layout.alt_peak) + bool(main.prefix)
            declaration = varuint(mode) + varuint(layout.main_peak)
            if layout.alt_peak:
                declaration += varuint(2 * alternate.width + bool(alternate.prefix)) + varuint(layout.alt_peak)
            row["layout"] = "bounded stacks"
            row["storage_bytes"] = len(main.data) + len(alternate.data)
        else:
            width = next(iter(layout.main_widths), 0)
            capacity = layout.max_group
            assert replay_history(engine, run, width, capacity) == expected
            declaration = bytes(varuint(width) + varuint(capacity)) if width else b""
            row.update(layout=f"history {capacity}x{width}" if width else "none",
                       storage_bytes=width * capacity)
            if flat and width:
                inferred = flat_history_layout(program)
                if inferred:
                    assert inferred.width == width and inferred.slots >= capacity
                    assert replay_history(engine, run, inferred.width, inferred.slots) == expected
                    row["inferred_history"] = f"{inferred.slots}x{inferred.width}"
        candidate = bytes(declaration) + program
        row.update(candidate_raw=len(candidate), candidate_4h=compressed(candidate))
        yield row


def hash_variants():
    from hash_routines_range import range_vm
    key, msg, data = hash_routines.sample()
    for variant in hash_routines.VARIANTS:
        engine = range_vm() if variant.chain == "range" else vm
        _, program = hash_routines.compile_program(key, variant.name)

        def run(name=variant.name):
            messages = []
            counters = hash_routines.reference(key, msg, data, name, messages=messages)
            return counters, messages

        yield variant.name, program, engine, run, False


if __name__ == "__main__":
    cases = [(name, program, vm, partial(body_result, program, stream, tx),
              tx.context.leaf_version == vm.STACK_LEAF_VERSION)
             for name, program, stream, tx in catalog()]
    with TemporaryDirectory() as directory:
        encoder = parse.build_parser(directory)
        writer = csv.DictWriter(sys.stdout, lineterminator="\n", fieldnames=(
            "suite", "example", "layout", "raw", "candidate_raw", "four_h", "candidate_4h",
            "storage_bytes", "inferred_history", "writes", "stale_groups", "stack_ops"))
        writer.writeheader()
        for suite, examples in (("playground", cases), ("FIPS routine study", hash_variants())):
            for row in measure(examples, encoder):
                writer.writerow(dict(suite=suite, **row))
