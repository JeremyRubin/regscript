"""Execution, scan and cost checks for additional packed instructions."""

from functools import partial
from hashlib import sha256
import unittest

from register_deque import ARRAY_FLAG, BankOp, bank_op, bank_source, deque_program
from register_encoding import branch, constant, sha256stream, specstr, tapbranch, trim, trim_all
from register_policy import word
from register_vm import scan_program, stack_items
from script_vm import ScriptFailure, p2mr_root, tagged_hash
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


class StreamingTests(unittest.TestCase):
    def test_extension_assignment(self):
        self.assertEqual(sha256stream(1, 0, 2, 3, finalize=True).hex(), "b13180020203")
        for body in (specstr(0, 16), specstr(0, 22), sha256stream(1, 0)):
            code = deque_program([], body)
            self.assertTrue(scan_program(code)[2])
            self.assertFalse(scan_program(code, extensions=True)[2])
        for n in (7, 15, 23):
            self.assertTrue(scan_program(deque_program([], specstr(1, n)), extensions=True)[2])

    def test_split_and_exact_charge(self):
        # Two vector reads, one update and a finalization with an eight-byte tail.
        main = (constant(1, bytes(505)) + specstr(0, 16)
                + sha256stream(0, 0, 0x21, 0x21, 0x28) + sha256stream(0, 0, 1, finalize=True))
        code = deque_program([], main)
        ticks = (len(code) + 7) // 8 + 65 + 1 + 12 + 13
        vm = run(code, budget=ticks)
        self.assertEqual(vm.registers[0], sha256(bytes(1025)).digest())
        self.assertEqual((vm.calls, vm.blocks, vm.budget), (2, 17, 0))
        with self.assertRaisesRegex(ScriptFailure, "budget"):
            run(code, budget=ticks - 1)

    def test_tagged_states(self):
        tags = (b"TapLeaf", b"TapBranch", b"TapSighash", b"TapTweak", b"BIP0340/challenge",
                b"RegisterScript/BIP340SCHNORR/expand")
        for n, tag in enumerate(tags, 17):
            code = deque_program([], specstr(0, n) + sha256stream(1, 0, 0x11, 0x12, finalize=True))
            vm = run(code)
            self.assertEqual(vm.registers[1], tagged_hash(tag, b"\x01\x02"))
            self.assertEqual(vm.blocks, 1)

    def test_padding_and_grouped_pops(self):
        for n in (0, 55, 56, 63, 64, 65, 127, 128, 520):
            prefix = bytes(i % 251 for i in range(n))
            main = (specstr(0, 16) + constant(1, prefix) + sha256stream(0, 0, 1)
                    + sha256stream(2, 0, finalize=True)
                    + constant(15, b"ab") + constant(15, b"cd")
                    + sha256stream(15, 0, stack_items(2), finalize=True))
            vm = run(deque_program([], main))
            self.assertEqual(vm.registers[2], sha256(prefix).digest())
            self.assertEqual(vm.banks[0].peek(0), sha256(prefix + b"abcd").digest())
            self.assertEqual(vm.registers[0][32:], n.to_bytes(8, "little") + prefix[n - n % 64:])

    def test_size_limits(self):
        state = bytes(32) + ((1 << 61) - 1).to_bytes(8, "little") + bytes(63)
        for initial, segments in ((bytes(39), ()), (bytes(41), ()), (state, (0x11,)),
                                  (bytes(40), (0x21,) * 4 + (0x10,))):
            with self.assertRaises(ScriptFailure):
                run(deque_program([], constant(0, initial) + sha256stream(1, 0, *segments)))
        main = specstr(0, 16) + sha256stream(0, 0, *(0x21,) * 4, finalize=True)
        self.assertEqual(run(deque_program([], main)).registers[0], sha256(bytes(1024)).digest())
        with self.assertRaises(ScriptFailure):
            scan_program(deque_program([], branch(0x10, main[:-1])), extensions=True)


class TapBranchTests(unittest.TestCase):
    def test_fold_wrapped_bank_in_two_steps(self):
        a, b, leaf = (bytes([i]) * 32 for i in (1, 255, 2))
        body = b"".join(constant(0, item) + bank_op(BankOp.WRITE, 0, 0)
                        for item in (bytes(32), a, b))
        body += constant(0, leaf) + tapbranch(0, 0, 0, 0x11)
        body += bank_op(BankOp.COUNT, 0, 1) + tapbranch(2, 0, 0, 1)
        vm = run(deque_program([(32, 2)], body))
        self.assertEqual(vm.registers[:3], [p2mr_root(leaf, b"\xdb" + a), word(1),
                                           p2mr_root(leaf, b"\xdb" + a + b)])
        self.assertEqual((vm.banks[0].count, vm.calls, vm.blocks), (0, 2, 6))

    def test_bounds_and_exact_funding(self):
        for count in (0, 128):
            body = constant(1, word(count)) + tapbranch(0, 0x2c, 0, 1)
            code = deque_program([(ARRAY_FLAG + 32, 128)], body)
            ticks = (len(code) + 7) // 8 + 1 + 2 + 2 + (count + 9) // 8 + 4 * count
            vm = run(code, budget=ticks)
            self.assertEqual(vm.registers[0], p2mr_root(bytes(32), b"\xdb" + bytes(count * 32)))
            self.assertEqual((vm.banks[0].count, vm.budget), (128 - count, 0))
            with self.assertRaisesRegex(ScriptFailure, "budget"):
                run(code, budget=ticks - 1)
        for width, count in ((32, 129), (16, 0), (552, 0)):
            body = constant(1, word(count)) + tapbranch(0, 0x2c, 0, 1)
            with self.assertRaises(ScriptFailure):
                run(deque_program([(ARRAY_FLAG + width, 129)], body))
        with self.assertRaises(ScriptFailure):
            run(deque_program([(32, 1)], tapbranch(0, 0x2c, 0, 0x11)))

    def test_path_scan(self):
        header = bytes.fromhex("bf 32 2c 00 10")
        code = deque_program([], branch(0x10, header))
        self.assertTrue(scan_program(code)[2])
        with self.assertRaises(ScriptFailure):
            scan_program(code, extensions=True)
