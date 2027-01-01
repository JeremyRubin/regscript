"""Exercise synthesized sequences in the current packed Python interpreter."""

from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "demo"))

from register_encoding import constant, zeros
from register_policy import PolicyOp, word
from register_vm import policy_op
from test_register_packed import run_packed
from values import BYTES, EMPTY, LOGIC, UNARY, bases, shortest


class ValueTests(unittest.TestCase):
    def check_program(self, target, expected, *, boolean_words=False, kept=BYTES + LOGIC):
        size, steps, scratch, code = shortest(target, boolean_words=boolean_words, kept=kept)
        self.assertEqual((size, steps, scratch), expected)
        self.assertEqual(len(code), steps)
        regs = {"a": 0, "b": 1, "d": 2, EMPTY: zeros(0), "b1": 0x11}
        body = b""
        for op, dst, *args in code:
            self.assertNotEqual(op, target)
            self.assertIn(op, kept)
            self.assertNotIn(dst, ("a", "b"))
            body += policy_op(PolicyOp[op], regs.setdefault(dst, len(regs)), *(regs[k] for k in args))
        self.assertEqual(len(body), size)
        self.assertEqual(len(regs) - 5, scratch)

        cases = (word(0), word(1)) if boolean_words else (
            b"", b"\0", b"\1", b"\2", b"\x80", b"\xff\0", bytes(520), bytes(519) + b"\x80")
        arity = 1 if target in UNARY else 2
        original = policy_op(PolicyOp[target], 3, *range(arity))
        for args in product(cases, repeat=arity):
            setup = b"".join(constant(i, x) for i, x in enumerate(args))
            vm = run_packed(b"\0" + setup + original + body, budget=4096)
            self.assertEqual(vm.registers[2], vm.registers[3])
            self.assertEqual(vm.dispatched, arity + 1 + steps)

    def test_subsets(self):
        first = ("OR", "INVERT", "NOT")
        second = ("AND", "INVERT", "NOT")
        self.assertEqual(bases(), [first, second])
        for kept, costs in [
            (first, {"AND": (24, 7, 1), "XOR": (25, 7, 1), "MOVE": (4, 1, 0),
                     "BOOLAND": (13, 4, 1), "BOOLOR": (10, 3, 0)}),
            (second, {"OR": (28, 8, 1), "XOR": (28, 8, 1), "MOVE": (4, 1, 0),
                      "BOOLAND": (16, 5, 1), "BOOLOR": (13, 4, 1)}),
        ]:
            for target, expected in costs.items():
                self.check_program(target, expected, kept=kept)
        self.assertEqual(bases(scratch=0), [("OR", "XOR", "INVERT", "BOOLAND")])
        self.assertEqual(bases(max_bytes=4), [("OR", "AND", "XOR", "INVERT", *LOGIC)])

    def test_byte_strings(self):
        self.check_program("MOVE", (4, 1, 0))
        self.check_program("AND", (12, 3, 0))
        self.check_program("OR", (12, 3, 0))
        self.check_program("XOR", (15, 4, 1))
        self.assertIsNone(shortest("INVERT"))

    def test_truth(self):
        self.check_program("NOT", (8, 2, 0))
        self.check_program("BOOLOR", (8, 2, 0))
        self.check_program("BOOLAND", (11, 3, 1))
        for op in ("NOT", "BOOLOR", "BOOLAND"):
            self.check_program(op, (4, 1, 0), boolean_words=True)
