"""Execution, scan and cost checks for additional packed instructions."""

from functools import partial
import unittest

from register_deque import ARRAY_FLAG, BankOp, bank_op, bank_source, deque_program
from register_encoding import branch, constant, trim, trim_all
from register_policy import word
from register_vm import scan_program
from script_vm import ScriptFailure
from test_register_packed import run_packed


run = partial(run_packed, extensions=True)


class TrimTests(unittest.TestCase):
    def test_trim_and_clear(self):
        self.assertEqual(trim(0, 0x12, 0x13).hex(), "5f001213")
        self.assertEqual(trim_all(63).hex(), "5fbf")
        self.assertTrue(scan_program(deque_program([], trim_all(0)))[2])
        # Literal and computed zeros preserve the bank. ALL consumes no selectors.
        main = (constant(0, word(0)) + trim(0, 0x10, 0x10) + trim(0, 0, 0)
                + trim(0, 0x12, 0x13) + bank_op(BankOp.COUNT, 0, 1)
                + trim_all(0) + bank_op(BankOp.COUNT, 0, 2))
        code = deque_program([(ARRAY_FLAG + 8, 8)], main)
        ticks = (len(code) + 7) // 8 + 1 + 7 + 1
        vm = run(code, budget=ticks)
        self.assertEqual((vm.budget, vm.registers[1:3]), (0, [word(3), word(0)]))
        with self.assertRaisesRegex(ScriptFailure, "budget"):
            run(code, budget=ticks - 1)

    def test_wrapped_and_aliased(self):
        body = b"".join(constant(0, word(i)) + bank_op(BankOp.WRITE, 0, 0) for i in (9, 1, 7, 1))
        # The oldest and newest are both one. Resolve both before discarding either.
        body += trim(0, bank_source(0, 0), bank_source(0, 2))
        vm = run(deque_program([(8, 3)], body))
        self.assertEqual((vm.banks[0].count, vm.banks[0].peek(0)), (1, word(7)))

    def test_trim_scan_and_execution_failures(self):
        for bad in (b"\x5f", b"\x5f\x00", b"\x5f\x00\x10"):
            with self.assertRaises(ScriptFailure):
                scan_program(deque_program([], branch(0x10, bad)), extensions=True)
        for bad in (b"\x5f\xc0", b"\x5f\x40\x10\x10", trim_all(1), trim(0, 0x10, 0x11)):
            self.assertEqual(run(deque_program([], branch(0x10, bad))).dispatched, 1)
            with self.assertRaises(ScriptFailure):
                run(deque_program([], bad))
