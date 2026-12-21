"""Exercise declared bank storage through the authenticated Register Script entry point."""

import unittest
from hashlib import sha256
from unittest.mock import patch

from fips205_spend import make_p2mr_transaction
from register_deque import ARRAY_FLAG, BankOp, bank_op, bank_source, batch, call_routine, deque_program, uint
from register_fips205 import emit, static_repeat
from register_policy import PolicyOp as P, word
from register_vm import (
    DEQUE_LEAF_VERSION, MAX_ITEM, Op, STACK_DEST, STACK_LEAF_VERSION,
    execute_register, hash_widths, policy_const, policy_if, policy_op, stack_items,
)
from script_vm import ScriptFailure


def run(code, payload=b"", version=DEQUE_LEAF_VERSION):
    tx = make_p2mr_transaction(code, leaf_version=version, sibling_hash=None)
    return execute_register(code, [payload], tx.control_block, sighash_context=tx.context)


def verify(register, value):
    return emit(Op.VERIFY_EQUAL, register, 0xff, len(value)) + value


class RegisterDequeTest(unittest.TestCase):
    def test_mix_history_and_stack_on_one_bank(self):
        # a,b,c fills the bank. Overwrite a with d; the two pops leave only c.
        push = emit(Op.READ, 0, 1) + bank_op(BankOp.PUSH, 0, 0)
        body = b"".join((
            static_repeat(3, push), emit(Op.READ, 0, 1), bank_op(BankOp.WRITE, 0, 0),
            bank_op(BankOp.POP, 0, 1), verify(1, b"d"),
            bank_op(BankOp.POPFRONT, 0, 2), verify(2, b"b"),
            bank_op(BankOp.COUNT, 0, 0), verify(0, word(1)),
            bank_op(BankOp.READ, 0, 1, literal_age=0), verify(1, b"c"),
            static_repeat(1, policy_op(P.MOVE, 2, bank_source(0, 7)) + verify(2, b"c")),
        ))
        run(deque_program([(1, 3)], body), b"abcd")
        with self.assertRaisesRegex(ScriptFailure, "out of range"):
            run(deque_program([(1, 3)], body + bank_op(BankOp.READ, 0, 1, 1)), b"abcd")
        with self.assertRaisesRegex(ScriptFailure, "full"):
            run(deque_program([(1, 3)], static_repeat(4, push)), b"abcd")

    def test_move_pushes_a_borrowed_slot_across_wrap(self):
        value = b"abcdefghi"
        banks = [(MAX_ITEM + len(value), 2)]
        # Drop the short first slot. MOVE must write its new length and
        # copy the second slot without corrupting the borrowed value.
        start = (policy_const(0, b"x") + bank_op(BankOp.PUSH, 0, 0)
                 + policy_const(0, value) + bank_op(BankOp.PUSH, 0, 0)
                 + bank_op(BankOp.POPFRONT, 0, 1))
        move = policy_op(P.MOVE, STACK_DEST, bank_source(0, 0))
        check = (bank_op(BankOp.POPFRONT, 0, 1) + verify(1, value)
                 + bank_op(BankOp.POP, 0, 1) + verify(1, value))
        result = run(deque_program(banks, start + move + check))
        # MOVE costs one dispatch, two ticks for the bank read and two for the copy.
        self.assertEqual(result.budget_spent, 38)
        with self.assertRaisesRegex(ScriptFailure, "full"):
            run(deque_program(banks, start + move + move))

    def test_indexed_write_preserves_count_and_neighbors_after_wrap(self):
        push = emit(Op.READ, 0, 1) + bank_op(BankOp.WRITE, 0, 0)
        prefix = static_repeat(4, push) + policy_const(2, word(1)) + policy_const(0, b"x")
        body = (prefix + bank_op(BankOp.BWRITE, 0, 0, 0xc2)
                + bank_op(BankOp.COUNT, 0, 1) + verify(1, word(3))
                + bank_op(BankOp.POPFRONT, 0, 1) + verify(1, b"b")
                + bank_op(BankOp.POPFRONT, 0, 1) + verify(1, b"x")
                + bank_op(BankOp.POP, 0, 1) + verify(1, b"d"))
        run(deque_program([(1, 3)], body), b"abcd")
        with self.assertRaisesRegex(ScriptFailure, "age"):
            run(deque_program([(1, 3)], prefix + bank_op(BankOp.BWRITE, 0, 0, 3)), b"abcd")
        with self.assertRaisesRegex(ScriptFailure, "width"):
            run(deque_program([(1, 3)], prefix + bank_op(BankOp.BWRITE, 0, 2, 0)), b"abcd")

    def test_indexed_write_uses_variable_slot_length(self):
        bank = 17
        body = (policy_const(0, b"abc") + bank_op(BankOp.PUSH, bank, 0)
                + bank_op(BankOp.BWRITE, bank, 1, literal_age=0)
                + bank_op(BankOp.READ, bank, 2, 0) + verify(2, b"")
                + bank_op(BankOp.BWRITE, bank, 0, 0) + bank_op(BankOp.READ, bank, 1, 0)
                + verify(1, b"abc"))
        run(deque_program([(523, 1)] * (bank + 1), body))
        with self.assertRaisesRegex(ScriptFailure, "age"):
            run(deque_program([(523, 1)], bank_op(BankOp.BWRITE, 0, 0, 0)))

    def test_variable_width_slots_and_wide_bank_id(self):
        declarations = [(1, 1)] * 63 + [(MAX_ITEM + 4, 2)]
        push_arg = policy_op(P.ARG, 0) + bank_op(BankOp.PUSH, 63, 0)
        body = (static_repeat(2, push_arg) + bank_op(BankOp.POPFRONT, 63, 1)
                + verify(1, b"") + bank_op(BankOp.POP, 63, 1) + verify(1, b"abc"))
        run(deque_program(declarations, body), b"\0\3abc")
        with self.assertRaisesRegex(ScriptFailure, "wrong width"):
            run(deque_program(declarations, push_arg), b"\5abcde")
        with self.assertRaisesRegex(ScriptFailure, "undeclared"):
            run(deque_program([], bank_op(BankOp.COUNT, 63, 0)))
        run(deque_program([], policy_if(0x20, bank_op(BankOp.COUNT, 63, 0))))

    def test_inline_arithmetic_charges_and_word_width(self):
        # One declaration plus one unit for each eight-byte store and each
        # bank source in ADD, independent of sharing the same source twice.
        src = bank_source(0, 0)
        base = policy_const(0, word(5)) + bank_op(BankOp.WRITE, 0, 0)
        result = run(deque_program([(8, 2)], base + policy_op(P.ADD, 1, src, src) + verify(1, word(10))))
        self.assertEqual((result.decoded_positions, result.budget_spent), (4, 14))
        with self.assertRaisesRegex(ScriptFailure, "eight-byte word"):
            run(deque_program([(521, 1)], policy_const(0, b"\5") + bank_op(BankOp.WRITE, 0, 0)
                              + policy_op(P.ADD, 1, src, 0x10)))

    def test_width_bounds_and_header_scan(self):
        run(deque_program([(520, 1000)], b""))
        for code in (
            uint(1) + uint(520) + uint(1001) + b"\0",
            uint(1) + uint(1040) + uint(1000) + b"\0",
            bytes.fromhex("01 80 00 01 00"), bytes.fromhex("01 00 01 00"),
            bytes.fromhex("00 01 00"), bytes.fromhex("00 02 02 02 b0 15"),
            deque_program([], policy_if(0x20, bytes.fromhex("b0 40 ff 80 00"))),
            deque_program([], policy_if(0x20, bytes.fromhex("bf 60"))),
        ):
            with self.subTest(code=code.hex()), self.assertRaises(ScriptFailure):
                run(code)

    def test_zero_filled_arrays_and_empty_banks(self):
        arrays = [(ARRAY_FLAG + 2, 3), (ARRAY_FLAG + 522, 2), (2, 3)]
        body = (bank_op(BankOp.COUNT, 0, 1) + verify(1, word(3))
                + bank_op(BankOp.READ, 0, 1, 2) + verify(1, bytes(2))
                + bank_op(BankOp.POPFRONT, 1, 1) + verify(1, b"")
                + bank_op(BankOp.COUNT, 1, 1) + verify(1, word(1))
                + policy_const(0, b"xy") + bank_op(BankOp.BWRITE, 0, 0, 1)
                + bank_op(BankOp.READ, 0, 1, 1) + verify(1, b"xy")
                + bank_op(BankOp.POP, 0, 1) + verify(1, bytes(2))
                + bank_op(BankOp.PUSH, 0, 0) + bank_op(BankOp.COUNT, 2, 1) + verify(1, word(0)))
        run(deque_program(arrays, body))
        for op in (BankOp.READ, BankOp.BWRITE):
            with self.assertRaisesRegex(ScriptFailure, "out of range"):
                run(deque_program(arrays, bank_op(op, 2, 0, 0)))
        for capacity in (1, 520000):
            program = deque_program([(ARRAY_FLAG + 1, capacity)], b"")
            self.assertEqual(run(program).budget_spent, (len(program) + 7) // 8 + 1)
        for code in (1041, ARRAY_FLAG, ARRAY_FLAG + 1041):
            with self.assertRaises(ValueError):
                deque_program([(code, 1)], b"")

    def test_bank_routines_share_storage_and_loop_ordinal(self):
        write = policy_op(P.MOVE, 0, 0x30) + bank_op(BankOp.PUSH, 0, 0)
        read = bytes.fromhex("01 01") + emit(Op.VERIFY_EQUAL, 1, bank_source(0, 7))
        main = static_repeat(3, call_routine(0)) + static_repeat(3, call_routine(1))
        code = deque_program([(1, 5)], main, routines=[write, read])
        run(code, bytes(range(3)))

        def nest(body, depth):
            for _ in range(depth):
                body = static_repeat(1, body)
            return body

        run(deque_program([], nest(call_routine(0), 2), routines=[nest(policy_const(0, b""), 2)]))
        with self.assertRaisesRegex(ScriptFailure, "nesting"):
            run(deque_program([], nest(call_routine(0), 3), routines=[nest(policy_const(0, b""), 2)]))
        for invalid in (call_routine(0), b"\xf0"):
            with self.subTest(invalid=invalid.hex()), self.assertRaises(ScriptFailure):
                run(deque_program([], b"\xf0", routines=[policy_if(0x20, invalid)]))
        with self.assertRaisesRegex(ScriptFailure, "routine call"):
            run(deque_program([], policy_if(0x20, call_routine(0))))

    def test_call_and_batch_combined_if_depth(self):
        body = policy_if(0x20, policy_const(0, b""))
        for invoke in (call_routine(1), batch(1, [0, 0], [], [(1, [])])):
            with self.subTest(invoke=invoke.hex()):
                main = invoke
                for _ in range(31):
                    main = policy_if(0x11, main)
                run(deque_program([], main, routines=[body, b""]))
                # The callee's second IF counts even inside its skipped arm.
                with self.assertRaisesRegex(ScriptFailure, "nesting limit"):
                    run(deque_program([], main, routines=[policy_if(0x20, body), b""]))

    def test_previous_routine_body_with_distinct_batch_arities(self):
        body = verify(0, b"a") + verify(1, b"b")
        calls = batch(1, [2, 1, 0, 1, 0], [], [
            (0, [b"a", b"b"]), (1, [b"a"]), (2, []), (3, [b"x"]), (4, []),
        ])
        other = verify(0, b"x")
        shared = deque_program([], calls, routines=[body, b"", b"", other, b""])
        expanded = deque_program([], calls, routines=[body, body, body, other, other])
        self.assertEqual(len(expanded) - len(shared), 2 * len(body) + len(other))
        run(shared)
        run(expanded)

    def test_batch_cursors_and_visits(self):
        # Both calls read r0 then r1. Each visit restarts cursor 0 at newest.
        push = emit(Op.READ, 0, 1) + bank_op(BankOp.PUSH, 0, 0)
        checks = [verify(0, b"a") + verify(1, b"b"), verify(0, b"x")]
        calls = batch(3, [2, 1], [0], [
            (0, [(0, 1), (0, -1)]), (1, [b"x"]),
        ])
        code = deque_program([(1, 2)], static_repeat(2, push) + calls, routines=checks)
        run(code, b"ab")
        with self.assertRaisesRegex(ScriptFailure, "out of range"):
            run(deque_program([(1, 2)], push + calls, routines=checks), b"a")
    def test_batch_restores_outer_ordinal(self):
        get_ordinal = policy_op(P.MOVE, 1, 48)
        schedule = batch(2, [0], [], [(0, [])])
        check_outer = emit(Op.READ, 0, 1) + emit(Op.VERIFY_EQUAL, 0, 0x30)
        main = static_repeat(2, schedule + verify(1, b"\x01") + check_outer)
        run(deque_program([], main, routines=[get_ordinal]), b"\x00\x01")

    def test_batch_work(self):
        schedule = batch(2, [1], [], [(0, [b"x"])])
        body = policy_const(1, b"")
        report = run(deque_program([], schedule, routines=[body]))
        self.assertEqual((report.decoded_positions, report.budget_spent), (5, 13))

    def test_batch_structural_validation_in_skipped_branches(self):
        # Any malformed operand or undeclared cursor is rejected before execution.
        for bad in ("b1 3e 00 01 00 00 00", "b0 3e 00 00 00 00",
                    "b0 3e 00 01 10 00 00", "b0 3e 00 01 00 00 01",
                    "b0 3e 00 01 00 01 01 00", "b0 3e 00 03 01 00 00 01 00",
                    "b0 3e 00 04 01 00 00 00 80 00", "b0 3e 00 04 01 00 00 00 89 04"):
            with self.subTest(bad=bad), self.assertRaises(ScriptFailure):
                run(deque_program([(1, 1)], policy_if(0x20, bytes.fromhex(bad)),
                                  routines=[policy_const(0, b"")]))
        calls = batch(1, [0], [0], [(0, [])])
        fits = deque_program([(1, 519996)], calls, routines=[policy_const(0, b"")])
        run(fits)
        with self.assertRaisesRegex(ScriptFailure, "cursors exceed arena"):
            run(deque_program([(1, 519997)], policy_if(0x20, calls),
                              routines=[policy_const(0, b"")]))
        with self.assertRaisesRegex(ScriptFailure, "invalid batch position"):
            run(deque_program([], b"\xf0", routines=[calls]))
        nested = batch(1, [0], [], [(0, [])])
        for _ in range(4):
            nested = static_repeat(1, nested)
        with self.assertRaisesRegex(ScriptFailure, "invalid batch position"):
            run(deque_program([], nested, routines=[policy_const(0, b"")]))
        deep = policy_const(0, b"")
        for _ in range(4):
            deep = static_repeat(1, deep)
        with self.assertRaisesRegex(ScriptFailure, "nesting limit"):
            run(deque_program([], batch(1, [0], [], [(0, [])]), routines=[deep]))

    def test_sighash_uses_global_routine_offset(self):
        check = emit(Op.SIGHASH, 0, 0x40) + emit(Op.READ, 1, 32) + emit(Op.VERIFY_EQUAL, 0, 1)
        main = call_routine(0) + batch(1, [0], [], [(0, [])]) + check
        code = deque_program([], main, routines=[check])
        tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
        routine = tx.context.digest(code, code.index(check))
        run(code, routine * 2 + tx.context.digest(code, code.rindex(check)))

    def test_reserved_operations_are_versioned(self):
        # e8 still treats b0 40 as a complete SUCCESS marker with no age.
        self.assertEqual(run(bytes.fromhex("b0 40"), version=STACK_LEAF_VERSION).decoded_positions, 0)
        with self.assertRaisesRegex(ScriptFailure, "missing operand"):
            run(deque_program([], bytes.fromhex("b0 40")))

    def test_unassigned_policy_markers(self):
        for kind in (0x0c, 0x0d, 0x0f, *range(0x16, 0x1c)):
            for dst in range(16):
                marker = bytes((0xb0 + dst, kind))
                run(deque_program([], marker + b"\xb0"))
                run(deque_program([], policy_if(0x20, static_repeat(1, marker))), b"unused")
                run(deque_program([], policy_const(0, marker) + verify(0, marker)))
                with self.assertRaises(ScriptFailure):
                    run(deque_program([], b"", routines=[marker]))

    def test_hash_programs_by_leaf_version(self):
        prefix = policy_const(0, b"abc")
        for kind, hexdigest in (
            (0x0c, "8eb208f7e05d987a9b044a8e98c6b087f15a0bfc"),
            (0x0d, "a9993e364706816aba3e25717850c26c9cd0d89d"),
            (0x0f, "bb1be98c142444d7a56aa3981c3942a978e4dc33"),
        ):
            with self.subTest(kind=kind):
                code = prefix + bytes((0xb1, kind, 0)) + verify(1, bytes.fromhex(hexdigest))
                run(code, version=STACK_LEAF_VERSION)
        digest = sha256(b"abc").digest()
        code = (prefix + emit(Op.HASH, 1, 32, 1, 0) + verify(1, digest)
                + policy_op(P.HASH256, 1, 0) + verify(1, sha256(digest).digest()))
        self.assertEqual(run(deque_program([], code)).hash_calls, 3)

    def test_zero_round_chain_reuses_its_consumed_state_slot(self):
        value = b"abcdefghi"
        # Read the only slot as state, then remove it as a prefix segment.
        # With start == end the output borrows that same slot on push.
        chain = emit(Op.CHAIN, STACK_DEST, bank_source(0, 0), 0x11, 1,
                     hash_widths(1, len(value)), 1, stack_items(1))
        body = (policy_const(STACK_DEST, value) + chain
                + bank_op(BankOp.POP, 0, 1) + verify(1, value))
        result = run(deque_program([(MAX_ITEM + len(value), 1)], body))
        self.assertEqual((result.hash_calls, result.hash_compression_blocks), (0, 0))

    def test_zero_depth_path_only_hashes_a_flagged_leaf(self):
        value = b"abcdefghijklmnop"
        # Empty prefix, height zero and one-byte index zero.
        leaf = sha256(b"\x00\x00" + value).digest()[:len(value)]
        pop = bank_op(BankOp.POP, 0, 0)
        for mode, expected, calls in ((0, value, 0), (0x80, leaf, 1)):
            with self.subTest(mode=mode):
                path = emit(Op.PATH, STACK_DEST, 0x20, 0x10, mode, hash_widths(1, len(value)),
                            bank_source(0, 0))
                body = (policy_const(STACK_DEST, value) + path
                        + pop + verify(0, expected) + pop + verify(0, value))
                result = run(deque_program([(MAX_ITEM + len(value), 2)], body))
                self.assertEqual((result.hash_calls, result.hash_compression_blocks), (calls, calls))

    def test_addressed_hashes_charge_once_before_hashing(self):
        # Three full-preimage rounds, two prefix spans. The flagged PATH
        # leaf takes one actual block and pays the two-block parent rate.
        chain = (emit(Op.READ, 0, 64) + emit(Op.READ, 1, 16)
                 + emit(Op.CHAIN, 2, 1, 0x11, 4, hash_widths(1, 16), 2, 0, 0x20))
        path = emit(Op.PATH, 0, 0x20, 0x10, 128, hash_widths(1, 32), 0xff)
        for body, stream, operations, calls, blocks in (
            (chain, bytes(80), 14, 3, 6), (path, bytes(32), 6, 1, 1),
        ):
            code = deque_program([], body)
            tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION)
            ticks = (len(code) + 7) // 8 + operations
            with self.subTest(body=body.hex()):
                result = execute_register(code, [stream], tx.control_block, sighash_context=tx.context,
                                          compute_ticks=ticks)
                self.assertEqual((result.budget_remaining, result.hash_calls, result.hash_compression_blocks),
                                 (0, calls, blocks))
                with patch("indexed_hash.sha256", wraps=sha256) as provider:
                    with self.assertRaisesRegex(ScriptFailure, "work budget exhausted"):
                        execute_register(code, [stream], tx.control_block, sighash_context=tx.context,
                                         compute_ticks=ticks - 1)
                    provider.assert_not_called()


if __name__ == "__main__":
    unittest.main()
