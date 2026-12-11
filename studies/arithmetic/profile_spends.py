"""Count executed ADD, SUB, LT, NUMEQUAL and MUL in the offline signed spends.

The arithmetic range and maximum wire width cover their inputs and outputs,
including both product halves. PEEK and TAKE have a separate index counter.
Field/address operations and arithmetic internal to a hash or curve backend
do not use Register Script word opcodes.
"""

from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy
import sys
from unittest.mock import patch

DEMO = Path(__file__).resolve().parents[2] / "demo"
sys.path.insert(0, str(DEMO))

import register_vm as vm
from register_policy import PolicyOp, word_value


ARITHMETIC = (PolicyOp.ADD, PolicyOp.SUB, PolicyOp.LT, PolicyOp.NUMEQUAL, PolicyOp.MUL)
INDICES = (PolicyOp.PEEK, PolicyOp.TAKE)


def contains_mul(code):
    # The scanner visits both IF arms and each REPEAT body, skipping literal data.
    if vm._scan_success(code, 0, len(code)):
        raise ValueError("expected a program without a reserved success marker")
    layouts = vm._POLICY_OPERAND_BYTES.copy()
    del layouts[PolicyOp.MUL]
    with patch.object(vm, "_POLICY_OPERAND_BYTES", layouts):
        return vm._scan_success(code, 0, len(code))


def profile(command, labels):
    reports = []

    class ProfiledMachine(vm._Machine):
        operation = None

        def __init__(self, *args, **kwargs):
            super().__init__(*args, **kwargs)
            self.counts = Counter()
            self.low = self.high = None
            self.word_bytes = self.index_max = 0
            self.initial_work = self.budget

        def run(self, code, *args, **kwargs):
            if self.dispatched == 0:
                self.encoded_mul = contains_mul(code)
            return super().run(code, *args, **kwargs)

        def sample(self, data):
            value = word_value(data, signed=True)
            self.low = value if self.low is None else min(self.low, value)
            self.high = value if self.high is None else max(self.high, value)
            self.word_bytes = max(self.word_bytes, len(data))

        def numeric_source(self, selector, iteration):
            data = super().numeric_source(selector, iteration)
            if self.operation in ARITHMETIC:
                self.sample(data)
            elif self.operation in INDICES:
                self.index_max = max(self.index_max, word_value(data))
            return data

        def write(self, destination, result):
            # MUL writes the high half inside the instruction and returns the low half.
            if self.operation == PolicyOp.MUL:
                self.sample(result)
            super().write(destination, result)

        def policy_value(self, kind, *args):
            self.operation = kind
            self.counts[kind] += 1
            result = super().policy_value(kind, *args)
            if kind in (PolicyOp.ADD, PolicyOp.SUB, PolicyOp.MUL):
                self.sample(result)
            self.operation = None
            return result

        def finish(self):
            super().finish()
            # The curve runner also quotes work with an artificial 2^63-unit budget.
            if self.initial_work <= vm.register_work_budget(vm.MAX_BLOCK_WEIGHT):
                reports.append(self)

    script, *args = command.split()
    path = DEMO / (script + ".py")
    with patch.object(vm, "_Machine", ProfiledMachine), patch.object(sys, "argv", [str(path), *args]):
        with redirect_stdout(StringIO()):
            runpy.run_path(str(path), run_name="__main__")
    for label, machine in zip(labels, reports, strict=True):
        values = "-" if machine.low is None else f"{machine.low}..{machine.high}"
        indices = sum(machine.counts[op] for op in INDICES)
        row = (label, machine.encoded_mul, machine.dispatched, *(machine.counts[op] for op in ARITHMETIC),
               values, machine.word_bytes, indices, machine.index_max if indices else "-")
        print(*row, sep="\t")


if __name__ == "__main__":
    print("spend", "contains MUL", "dispatch", "ADD", "SUB", "LT", "NUMEQUAL", "MUL",
          "arithmetic range", "max encoded bytes", "PEEK/TAKE", "max index", sep="\t")
    for command, labels in (
        ("register_stream --bip", ["FIPS funded", "FIPS unpadded"]),
        ("compact_wots", ["WOTS-26"]),
        ("compact_slh_signatures", ["Directory"]),
        ("shrincs_spend", ["SHRINCS stateful", "SHRINCS stateless"]),
        ("layered_ring", ["RING"]),
        ("wct_compact", ["WCT radix 64"]),
        ("wct_compact --radix128", ["WCT radix 128"]),
        ("wct_fast", ["Grouped WCT"]),
        ("wct_fast --cold-sign", ["Cold WCT"]),
        ("yukon_wct", ["WCT5"]),
        ("yukon_portable", ["FORS hypertree"]),
        ("yukon_register", ["Guarded graph"]),
        ("curves/run default-p521", ["P-521 curve instruction"]),
        ("finney_spend", ["Finney-384 in Script"]),
    ):
        profile(command, labels)
