"""Execution, scan and cost checks for additional packed instructions."""

from dataclasses import replace
from functools import partial
from hashlib import sha256
import unittest

from fips205_spend import make_p2mr_transaction
from inline_repeat import compact_size
from p2mr_transport import encode_program
from register_auth import TxInput
from register_deque import ARRAY_FLAG, BLOCK_COMPUTE_LIMIT, BankOp, bank_op, bank_source, deque_program
from register_encoding import (
    CHAIN_WITNESS, IV_SELECTOR, TxField, branch, chain_byte, constant, hash_segments, join_segments,
    loadpath, policy_op, sha256stream, slice_value, specstr, tapbranch, trim, trim_all, txget, verify_equal,
)
from register_fips205 import emit, static_repeat
from register_policy import PolicyOp, WordFormat, word
from register_validation import RegisterInput, verify_register_transaction
from register_vm import (
    DEQUE_LEAF_VERSION, Op, PackedMachine, execute_register, hash_widths, scan_program, stack_items,
)
from script_vm import ScriptFailure, p2mr_root, tagged_hash
from test_register_packed import run_packed as run


class PackedAluTests(unittest.TestCase):
    def test_binary_results_and_prices(self):
        # b3 and b2 distinguish logical truth from a bitwise operation.
        cases = (
            (PolicyOp.ADD, word(5)), (PolicyOp.SUB, word(1)), (PolicyOp.NUMEQUAL, word(0)),
            (PolicyOp.LT, word(0)), (PolicyOp.AND, b"\x02"), (PolicyOp.OR, b"\x03"),
            (PolicyOp.XOR, b"\x01"), (PolicyOp.EQUAL, word(0)),
            (PolicyOp.BOOLAND, word(1)), (PolicyOp.BOOLOR, word(1)),
        )
        for op, expected in cases:
            with self.subTest(op=op):
                code = policy_op(op, 2, 0x13, 0x12)
                self.assertEqual((code[0], len(code)), (0x82, 3))
                vm = run(deque_program([], code), budget=2 + (op == PolicyOp.EQUAL))
                self.assertEqual((vm.registers[2], vm.budget), (expected, 0))

    def test_literal_aliases_and_both_reads(self):
        op = partial(policy_op, PolicyOp.ADD, 3)
        self.assertEqual(op(0, 1), bytes.fromhex("83 00 01"))
        self.assertEqual(op(0x2f, 0), op(0, 0x10))
        self.assertEqual(policy_op(PolicyOp.SUB, 0, 0x11, 0), bytes.fromhex("80 11 20"))
        self.assertNotEqual(policy_op(PolicyOp.EQUAL, 0, 0, 0x20), policy_op(PolicyOp.EQUAL, 0, 0, 0x10))
        for kind, literal in ((PolicyOp.BOOLAND, 0x10), (PolicyOp.BOOLOR, 0x11)):
            with self.assertRaises(ScriptFailure):
                run(deque_program([], policy_op(kind, 0, literal, bank_source(0, 0))))
        for source in (15, 0x31, 0x3f, 0x80):
            with self.assertRaises(ValueError):
                op(source, 1)
        # Accidentally using a stack-leaf effect must not emit a SUCCESS marker.
        with self.assertRaises(ValueError):
            policy_op(PolicyOp.VERIFY, 0, 0)

    def test_group_boundaries_and_invalid_boolean_literals(self):
        for body in (b"\x80", b"\x8f\xf8"):
            with self.assertRaises(ScriptFailure):
                scan_program(deque_program([], branch(0x10, body)))
        marker = bytes.fromhex("8f f8 20")
        code = deque_program([], branch(0x10, marker) + b"\x52")
        self.assertEqual(run(code, b"unused").dispatched, 0)
        for body in (bytes.fromhex("80 f8 1f"), bytes.fromhex("80 f7 ff")):
            self.assertFalse(scan_program(deque_program([], body))[2])
        invalid = bytes.fromhex("80 40 12")
        self.assertEqual(run(deque_program([], branch(0x10, invalid))).dispatched, 1)
        with self.assertRaisesRegex(ScriptFailure, "boolean literal"):
            run(deque_program([], invalid))

    def test_single_scalar_join_discount(self):
        copy = join_segments(0, 0x21)
        self.assertEqual(policy_op(PolicyOp.MOVE, 0, 0x21), copy)
        with self.assertRaises(ValueError):
            policy_op(PolicyOp.MOVE, 0, stack_items(1))
        for body, ticks, value in (
            (copy, 2, bytes(256)),
            (join_segments(0, 0x21, framed=True), 37, word(256) + bytes(256)),
            (join_segments(15, 0x13) + join_segments(0, stack_items(1)), 6, b"\x03"),
            (join_segments(0, 0x10, 0x20), 5, b"\0"),
        ):
            with self.subTest(body=body):
                vm = run(deque_program([], body), budget=ticks)
                self.assertEqual((vm.budget, vm.registers[0]), (0, value))


class TrimTests(unittest.TestCase):
    def test_trim_and_clear(self):
        self.assertEqual(trim(0, 0x12, 0x13).hex(), "5f001213")
        self.assertEqual(trim_all(63).hex(), "5fbf")
        self.assertFalse(scan_program(deque_program([], trim_all(0)))[2])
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
                scan_program(deque_program([], branch(0x10, bad)))
        for bad in (b"\x5f\xc0", b"\x5f\x40\x10\x10", trim_all(1), trim(0, 0x10, 0x11)):
            self.assertEqual(run(deque_program([], branch(0x10, bad))).dispatched, 1)
            with self.assertRaises(ScriptFailure):
                run(deque_program([], bad))


class StreamingTests(unittest.TestCase):
    def test_stream_assignments(self):
        for body in (specstr(0, 16), specstr(0, 22)):
            code = deque_program([], body)
            self.assertFalse(scan_program(code)[2])
        for n in (7, 15, 23):
            self.assertTrue(scan_program(deque_program([], specstr(1, n)))[2])
        self.assertTrue(scan_program(deque_program([], b"\xb0\x31"))[2])
        self.assertFalse(scan_program(deque_program([], sha256stream(0, IV_SELECTOR)))[2])

    def test_stream_forms(self):
        self.assertEqual(sha256stream(1, 0, 2, 3, width=16).hex(), "110f03800203")
        self.assertEqual(sha256stream(1, IV_SELECTOR, 2, 3).hex(), "110003200203")
        self.assertEqual(sha256stream(1, IV_SELECTOR, 2, 3, width=16).hex(), "114f0203")
        for n in (0, 1, 5, 6, 7, 8, 64):
            selectors = [0x11] * n
            self.assertEqual(sha256stream(1, IV_SELECTOR, *selectors, width=32),
                             hash_segments(1, 32, *selectors))
            for framed in (False, True):
                prefix = word(1) if framed else b""
                expected = sha256((prefix + b"\x01") * n).digest()[:17]
                main = (sha256stream(0, IV_SELECTOR, *selectors, framed=framed)
                        + sha256stream(1, 0, width=17)
                        + sha256stream(2, IV_SELECTOR, *selectors, width=17, framed=framed))
                vm = run(deque_program([], main))
                self.assertEqual(vm.registers[1:3], [expected, expected])

    def test_stream_scan_and_source_failures(self):
        # Reject redundant long counts, explicit FINALIZE IV, widths on UPDATE
        # and unassigned count codes even when the branch is skipped.
        for bad in ("10 00 07 80 00", "10 00 c7 00 05 00 00 00 00 00", "10 1f 01 a0",
                    "10 00 c1 a0", "10 01 01 00", "10 00 c8", "10 00 ff"):
            with self.assertRaises(ScriptFailure):
                scan_program(deque_program([], branch(0x10, bytes.fromhex(bad))))
        for invalid in (sha256stream(1, 0), sha256stream(1, 0x10, width=32),
                        b"\x10\x00\x41" + bytes(65)):
            self.assertEqual(run(deque_program([], branch(0x10, invalid))).dispatched, 1)
            with self.assertRaises(ScriptFailure):
                run(deque_program([], invalid))

    def test_framed_pops_and_charge(self):
        # Each pop expands to two fields. One is empty, the other 48 bytes.
        pushes = constant(15, b"") + constant(15, bytes(48))
        fields = bytes(8) + (48).to_bytes(8, "little") + bytes(48)
        main = (pushes + join_segments(1, stack_items(2), framed=True)
                + pushes + sha256stream(2, IV_SELECTOR, stack_items(2), width=16, framed=True))
        code = deque_program([], main)
        ticks = (len(code) + 7) // 8 + 2 * (1 + 7) + (1 + 1 + 1 + 8) + (1 + 1 + 2 + 2)
        vm = run(code, budget=ticks)
        self.assertEqual(vm.registers[1:3], [fields, sha256(fields).digest()[:16]])
        self.assertEqual((vm.blocks, vm.budget, vm.banks[0].count), (2, 0, 0))
        with self.assertRaisesRegex(ScriptFailure, "budget"):
            run(code, budget=ticks - 1)

    def test_framed_join_limit(self):
        for size in (512, 513):
            main = constant(0, bytes(size)) + join_segments(0, 0, framed=True)
            if size == 512:
                self.assertEqual(run(deque_program([], main)).registers[0], word(size) + bytes(size))
            else:
                with self.assertRaisesRegex(ScriptFailure, "520 bytes"):
                    run(deque_program([], main))

    def test_split_and_exact_charge(self):
        # Two vector reads, one update and a finalization with an eight-byte tail.
        main = (constant(1, bytes(505)) + specstr(0, 16)
                + sha256stream(0, 0, 0x21, 0x21, 0x28) + sha256stream(0, 0, 1, width=32))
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
            code = deque_program([], specstr(0, n) + sha256stream(1, 0, 0x11, 0x12, width=32))
            vm = run(code)
            self.assertEqual(vm.registers[1], tagged_hash(tag, b"\x01\x02"))
            self.assertEqual(vm.blocks, 1)

    def test_padding_and_grouped_pops(self):
        for n in (0, 55, 56, 63, 64, 65, 127, 128, 520):
            prefix = bytes(i % 251 for i in range(n))
            main = (specstr(0, 16) + constant(1, prefix) + sha256stream(0, 0, 1)
                    + sha256stream(2, 0, width=32)
                    + constant(15, b"ab") + constant(15, b"cd")
                    + sha256stream(15, 0, stack_items(2), width=32))
            vm = run(deque_program([], main))
            self.assertEqual(vm.registers[2], sha256(prefix).digest())
            self.assertEqual(vm.banks[0].peek(0), sha256(prefix + b"abcd").digest())
            self.assertEqual(vm.registers[0][32:], n.to_bytes(8, "little") + prefix[n - n % 64:])

    def test_size_limits(self):
        state = bytes(32) + ((1 << 61) - 1).to_bytes(8, "little") + bytes(63)
        for initial, segments in ((bytes(39), ()), (bytes(41), ()), (state, (0x11,))):
            with self.assertRaises(ScriptFailure):
                run(deque_program([], constant(0, initial) + sha256stream(1, 0, *segments)))
        main = specstr(0, 16) + sha256stream(0, 0, 0x21, 0x21, 0x21, 0x21, 0x10, width=32)
        self.assertEqual(run(deque_program([], main)).registers[0], sha256(bytes(1025)).digest())
        direct = deque_program([], hash_segments(0, 32, 0x21, 0x21, 0x21, 0x21, 0x10))
        self.assertEqual(run(direct).registers[0], sha256(bytes(1025)).digest())
        with self.assertRaises(ScriptFailure):
            scan_program(deque_program([], branch(0x10, main[:-1])))

    def test_maximum_vector(self):
        data = bytes(i % 251 for i in range(520))
        main = constant(1, data) + specstr(0, 16) + sha256stream(0, 0, *([1] * 64), width=32)
        code = deque_program([], main)
        # 64 selectors, 64 expanded segments, 520 data blocks plus padding.
        ticks = (len(code) + 7) // 8 + 66 + 1 + 1 + 8 + 2 * 8 + 521
        vm = run(code, budget=ticks)
        self.assertEqual(vm.registers[0], sha256(data * 64).digest())
        self.assertEqual((vm.blocks, vm.budget), (521, 0))
        with self.assertRaisesRegex(ScriptFailure, "budget"):
            run(code, budget=ticks - 1)
        main = specstr(0, 16) + sha256stream(0, 0, stack_items(64), 0x20)
        with self.assertRaisesRegex(ScriptFailure, "too many segments"):
            run(deque_program([(ARRAY_FLAG + 1, 64)], main))


class ChainTests(unittest.TestCase):
    def test_indexed_witness_matches_expansion(self):
        digits = constant(14, b"\x03\x02\x00")
        suffix = (3, hash_widths(1, 2), 1, 0x11)
        finish = join_segments(0, stack_items(3))
        expanded = static_repeat(3, slice_value(1, 14, 0, 1, byte_units=True, indexed=True),
                                 emit(Op.READ, 2, 2), emit(Op.CHAIN, 15, 2, 1, *suffix))
        compact = static_repeat(3, emit(Op.CHAIN, 15, CHAIN_WITNESS, chain_byte(14), *suffix))
        code = deque_program([], digits + compact + finish)
        before = run(deque_program([], digits + expanded + finish), b"abcdef")
        after = run(code, b"abcdef")
        self.assertEqual(after.registers[0], before.registers[0])
        self.assertEqual((after.calls, after.blocks, after.dispatched), (4, 4, before.dispatched - 6))

    def test_chain_source_scope(self):
        indexed = emit(Op.CHAIN, 1, 0x10, chain_byte(0), 1, hash_widths(1, 1), 0)
        for bad in (indexed, static_repeat(2, indexed),
                    static_repeat(1, emit(Op.CHAIN, 1, chain_byte(0), 0x10, 1, 0, 0)),
                    static_repeat(1, join_segments(1, chain_byte(0)))):
            with self.assertRaises(ScriptFailure):
                run(deque_program([], constant(0, b"\x01") + bad))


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
        with self.assertRaises(ScriptFailure):
            scan_program(code)


class TransactionTests(unittest.TestCase):
    def test_amount_is_a_native_word(self):
        # Read a wire amount, add one satoshi, and mask its low bit.
        body = (txget(0, TxField.INPUT_AMOUNT, 0x10)
                + policy_op(PolicyOp.ADD, 1, 0, 0x11)
                + policy_op(PolicyOp.AND, 2, 1, 0x11)
                + policy_op(PolicyOp.LT, 3, 0, 1)
                + policy_op(PolicyOp.PACK, 4, 1, WordFormat.UNSIGNED_BE)
                + policy_op(PolicyOp.UNPACK, 5, 4, WordFormat.UNSIGNED_BE))
        vm = run(deque_program([], body))
        incremented = bytes.fromhex("a1 86 01 00 00 00 00 00")
        one = b"\x01" + bytes(7)
        self.assertEqual(vm.registers[1:6], [incremented, one, one, b"\x01\x86\xa1", incremented])

    def test_every_field(self):
        body = b"".join(txget(i, field, 0x10 if field.indexed else None) for i, field in enumerate(TxField))
        code = deque_program([], body)
        tx = make_p2mr_transaction(code, b"\x50\x42", leaf_version=DEQUE_LEAF_VERSION)
        context = tx.context
        leaf = context.authenticate_leaf(code, tx.control_block)
        inputs = (TxInput.selected(context, leaf, tx.control_block),)
        expected = [
            bytes.fromhex("02000000"), bytes(4), bytes.fromhex("01000000"), bytes.fromhex("01000000"),
            bytes(4), b"\x01", leaf, context.input_outpoint, context.input_sequence,
            (100_000).to_bytes(8, "little"), context.input_scriptpubkey,
            tx.serialized_output[:8], b"\x51", word(100_000), word(10_000),
        ]
        ticks = (len(code) + 7) // 8 + len(expected)
        vm = PackedMachine([b""], context, leaf, None, ticks, research=False)
        vm.execute(code, tx_inputs=inputs)
        self.assertEqual((vm.registers[:len(expected)], vm.budget), (expected, 0))
        execute = partial(execute_register, code, [b""], tx.control_block,
                          sighash_context=context, annex=context.annex)
        self.assertEqual(execute(compute_ticks=ticks).budget_remaining, 0)
        with self.assertRaisesRegex(ScriptFailure, "budget"):
            execute(compute_ticks=ticks - 1)

    def test_transaction_totals(self):
        total, fee = TxField.SPENDING_TOTAL, TxField.TX_FEE
        self.assertEqual(txget(0, total) + txget(1, fee), bytes.fromhex("b0300d b1300e"))
        for field in (total, fee):
            with self.assertRaisesRegex(ValueError, "index arity"):
                txget(0, field, 0x10)

        class Outputs(tuple):
            visits = 0

            def __iter__(self):
                self.visits += 1
                return super().__iter__()

        # Both scripts see the whole transaction, including an unrelated
        # input and an output whose script cannot be read into a register.
        code = deque_program([], static_repeat(8, txget(0, total), txget(1, fee))
                             + policy_op(PolicyOp.SUB, 2, 0, 1)
                             + verify_equal(0, word(210_000))
                             + verify_equal(1, word(123))
                             + verify_equal(2, word(209_877)))
        tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION)
        payments = ((200_000, b""), (9_877, bytes(521)))
        encoded = b"".join(word(n) + compact_size(len(s)) + s for n, s in payments)
        outputs = Outputs(payments)
        ctx = replace(tx.context, outputs=outputs, sha_outputs=sha256(encoded).digest())
        first = RegisterInput(ctx, (b"", code, tx.control_block))
        last = replace(first, context=replace(ctx, input_index=2, input_outpoint=bytes([2]) * 36))
        verify = partial(verify_register_transaction, (first, 1, last), BLOCK_COMPUTE_LIMIT)
        peer = TxInput(bytes(36), bytes(4), 10_000, b"")
        _, receipts = verify(other_inputs={1: peer})
        self.assertEqual(len(receipts), 2)
        self.assertEqual(outputs.visits, 1)
        wrong = replace(last, context=replace(last.context, sha_outputs=bytes(32)))
        with self.assertRaisesRegex(RuntimeError, "conflicting transaction outputs"):
            verify_register_transaction((first, 1, wrong), BLOCK_COMPUTE_LIMIT, other_inputs={1: peer})
        with self.assertRaisesRegex(RuntimeError, "host omitted"):
            verify()
        with self.assertRaisesRegex(RuntimeError, "out of range"):
            verify(other_inputs={1: replace(peer, amount=(1 << 64) - 1)})

    def test_tx_fee_requires_valid_outputs(self):
        code = deque_program([], txget(0, TxField.TX_FEE) + verify_equal(0, word(0)))
        tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION)
        execute = partial(execute_register, code, [b""], tx.control_block)
        execute(sighash_context=replace(tx.context, input_amount=90_000, sha_amounts=sha256(word(90_000)).digest()))
        with self.assertRaisesRegex(RuntimeError, "host omitted transaction outputs"):
            execute(sighash_context=replace(tx.context, outputs=None))
        with self.assertRaisesRegex(RuntimeError, "exceeding spent inputs"):
            execute(sighash_context=replace(tx.context, outputs=((100_001, b""),)))

    def test_current_path_and_replacement(self):
        # A scratch bank begins full and its physical start moves before the first load.
        main = (trim(0, 0x11, 0x10) + loadpath(0, 0x10) + loadpath(0, 0x10)
                + bank_op(BankOp.COUNT, 0, 1) + verify_equal(1, word(1))
                + txget(2, TxField.INPUT_LEAFHASH, 0x10) + tapbranch(2, 2, 0, 1)
                + txget(3, TxField.INPUT_SCRIPT, 0x10) + constant(4, b"\x52\x20")
                + bytes([0x64, 2, 4, 2]) + verify_equal(3, 4))
        code = deque_program([(ARRAY_FLAG + 32, 256)], main)
        tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION)
        receipt = execute_register(code, [b""], tx.control_block, sighash_context=tx.context)
        self.assertEqual((receipt.hash_calls, receipt.hash_compression_blocks), (1, 3))
        for width, slots in ((32, 127), (552, 128), (16, 128), (ARRAY_FLAG + 32, 128)):
            code = deque_program([(width, slots)], loadpath(0, 0x10)
                                 + bank_op(BankOp.COUNT, 0, 1) + verify_equal(1, word(0)))
            tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
            if width == ARRAY_FLAG + 32:
                execute_register(code, [b""], tx.control_block, sighash_context=tx.context)
            else:
                with self.assertRaisesRegex(ScriptFailure, "LOADPATH"):
                    execute_register(code, [b""], tx.control_block, sighash_context=tx.context)

    def test_another_register_input(self):
        other = deque_program([], constant(0, bytes(100)))
        peer = make_p2mr_transaction(other, leaf_version=DEQUE_LEAF_VERSION)
        item = encode_program(other)
        second = RegisterInput(replace(peer.context, input_index=1), (b"", item, peer.control_block))
        body = (txget(0, TxField.INPUT_LEAFHASH, 0x11) + loadpath(0, 0x11)
                + tapbranch(1, 0, 0, 0x11) + verify_equal(1, peer.output_program))
        code = deque_program([(32, 128)], body)
        tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION)
        first = RegisterInput(tx.context, (b"", code, tx.control_block))
        _, (a, b) = verify_register_transaction((first, second), BLOCK_COMPUTE_LIMIT)
        self.assertEqual((a.decoded_positions, b.decoded_positions), (4, 1))
        with self.assertRaises(ScriptFailure):
            verify_register_transaction((first, replace(second, witness=(b"", item, b"\xdb"))),
                                        BLOCK_COMPUTE_LIMIT)

    def test_external_host_path_and_missing_fields(self):
        leaf, sibling = bytes(32), bytes(range(32))
        body = (txget(0, TxField.INPUT_LEAFHASH, 0x11) + verify_equal(0, leaf)
                + loadpath(0, 0x11) + bank_op(BankOp.POP, 0, 0) + verify_equal(0, sibling))
        code = deque_program([(32, 128)], body)
        tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION)
        first = RegisterInput(tx.context, (b"", code, tx.control_block))
        verify = partial(verify_register_transaction, (first, 123), BLOCK_COMPUTE_LIMIT)
        external = TxInput(bytes(36), bytes(4), 0, b"\x51\x20" + bytes(32))
        with self.assertRaisesRegex(RuntimeError, "host omitted"):
            verify()
        with self.assertRaisesRegex(ScriptFailure, "no authenticated"):
            verify(other_inputs={1: external})
        verify(other_inputs={1: replace(external, leaf_hash=leaf, siblings=sibling)})

    def test_missing_outputs_and_inconsistent_current_path(self):
        code = deque_program([], txget(0, TxField.OUTPUT_COUNT))
        tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION)
        execute = partial(execute_register, code, [b""], tx.control_block)
        with self.assertRaisesRegex(RuntimeError, "host omitted transaction outputs"):
            execute(sighash_context=replace(tx.context, outputs=None))

        wrong = TxInput.selected(tx.context, bytes(32), tx.control_block)
        with self.assertRaisesRegex(RuntimeError, "disagrees with authenticated spend"):
            execute(sighash_context=tx.context, tx_inputs=(wrong,))
        with self.assertRaisesRegex(ValueError, "invalid authenticated path"):
            replace(wrong, siblings=bytes(4096 + 32))

    def test_indices_sizes_and_markers(self):
        for body in (loadpath(0, 0x10), txget(0, TxField.INPUT_SCRIPT, 0x10)):
            self.assertFalse(scan_program(deque_program([], body))[2])
            with self.assertRaises(ScriptFailure):
                scan_program(deque_program([], branch(0x10, body[:-1])))
        self.assertTrue(scan_program(bytes.fromhex("00 b0 30 0f"))[2])
        code = deque_program([], txget(15, TxField.OUTPUT_SCRIPT, 0x10))
        for size in (0, 520, 521):
            tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION, output_scriptpubkey=bytes(size))
            execute = partial(execute_register, code, [b""], tx.control_block, sighash_context=tx.context)
            if size <= 520:
                # One entry tick and one dispatch, including the largest stack write.
                self.assertEqual(execute(compute_ticks=2).budget_remaining, 0)
                with self.assertRaisesRegex(ScriptFailure, "budget"):
                    execute(compute_ticks=1)
            else:
                with self.assertRaisesRegex(ScriptFailure, "exceeds"):
                    execute()
        for field in (TxField.INPUT_AMOUNT, TxField.OUTPUT_SCRIPT):
            code = deque_program([], txget(0, field, 0x11))
            tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION)
            with self.assertRaisesRegex(ScriptFailure, "out of range"):
                execute_register(code, [b""], tx.control_block, sighash_context=tx.context)
