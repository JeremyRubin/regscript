"""Native register branches, signing sites, stacks and witness framing."""

import unittest

from fips205_spend import make_p2mr_transaction
from inline_repeat import MAX_BLOCK_WEIGHT, compact_size
from register_fips205 import BYTE_UNITS, INDEX_BY_ITERATION, ITERATION, LITERAL, byte, emit, static_repeat, zeros
from register_policy import PolicyOp, scalar_word
from register_vm import (
    Op, STACK_DEST, STACK_LEAF_VERSION, execute_register, policy_arg, policy_const, policy_if, policy_op,
    stack_items,
)
from script_vm import ScriptFailure, encode_script_num
from witness_stream import pack_stream


SUCCESS_HEADERS = (
    bytes(range(0x20, 0x30)) + bytes(range(0x51, 0x60)) + bytes(range(0x80, 0x90))
    + b"\xcf" + bytes(range(0xf0, 0x100))
)


def argument(data):
    return compact_size(len(data)) + data


def expected(register, value):
    return emit(Op.VERIFY_EQUAL, register, LITERAL, len(value)) + value


def run_program(code, payload=b"", annex=None):
    tx = make_p2mr_transaction(code, annex, leaf_version=STACK_LEAF_VERSION)
    return execute_register(code, pack_stream(payload), tx.control_block, sighash_context=tx.context, annex=annex)


class RegisterControlTests(unittest.TestCase):
    def test_single_leaf_executes_against_its_committed_program(self):
        code = emit(Op.READ, 0, 2) + expected(0, b"ab")
        tx = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION, sibling_hash=None)
        self.assertEqual(tx.control_block, b"\xe9")
        self.assertEqual(tx.output_program, tx.context.tapleaf_hash(code))
        result = execute_register(code, [b"ab"], tx.control_block, sighash_context=tx.context)
        self.assertEqual((result.budget_spent, result.budget_remaining), (3, 709))
        with self.assertRaises(ScriptFailure):
            execute_register(code, [b"ac"], tx.control_block, sighash_context=tx.context)
        with self.assertRaises(ScriptFailure):
            execute_register(b"\xf0", [b"ab"], tx.control_block, sighash_context=tx.context)

    def test_success_in_unselected_repeat_skips_execution(self):
        fail = policy_op(PolicyOp.VERIFY, 0, byte(0))
        # The selected arm fails and the suffix is truncated. The other arm
        # contains a SUCCESS at an instruction boundary inside the repeat.
        for header in SUCCESS_HEADERS:
            with self.subTest(header=hex(header)):
                loop = static_repeat(35, bytes([header]))
                code = fail + policy_if(byte(1), fail, loop) + b"\xb0"
                result = run_program(code, b"unused witness")
                self.assertEqual((result.decoded_positions, result.budget_spent), (0, 0))

    def test_unassigned_policy_operations_succeed_at_every_destination(self):
        for operation in (0x21, 0x22, *range(0x2f, 0x100)):
            # Cycle through all 16 destination nibbles across the operation numbers.
            header = 0xb0 | (operation & 0x0f)
            with self.subTest(header=hex(header), operation=hex(operation)):
                result = run_program(bytes([header, operation]), b"unused witness")
                self.assertEqual(result.decoded_positions, 0)

    def test_retired_policy_kinds_are_complete_at_every_destination(self):
        for operation in (0x03, 0x10):
            for header in range(0xb0, 0xc0):
                with self.subTest(header=hex(header), operation=hex(operation)):
                    result = run_program(bytes((header, operation)), b"unread")
                    self.assertEqual((result.decoded_positions, result.budget_spent), (0, 0))

    def test_unused_policy_effect_destinations_are_complete_success_markers(self):
        for operation in (0x11, 0x12, 0x13, 0x14, 0x19, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f):
            for header in range(0xb1, 0xc0):
                with self.subTest(header=hex(header), operation=hex(operation)):
                    self.assertEqual(run_program(bytes([header, operation])).decoded_positions, 0)

    def test_success_byte_in_literals_and_operands(self):
        literal = SUCCESS_HEADERS + bytes.fromhex("b7 70 bf 14")
        repeat_literal = policy_const(0, literal) + static_repeat(3, emit(Op.JOIN, 1, 2, 1, 0))
        check_literal = repeat_literal + expected(1, literal * 3)
        run_program(check_literal)
        for code, payload in (
            (check_literal, b""),
            (bytes.fromhex("b0 1f f0"), b""),
            (emit(Op.READ, 0, 0xf0), bytes(0xf0)),
        ):
            with self.subTest(code=code.hex()), self.assertRaisesRegex(ScriptFailure, "verification failed"):
                run_program(code + policy_op(PolicyOp.VERIFY, 0, byte(0)), payload)

    def test_malformed_encoding_precedes_success(self):
        success = b"\xf0"
        truncated_const = bytes.fromhex("b0 00 02 61")
        run_program(policy_if(byte(1), success, truncated_const))
        for code in (
            policy_if(byte(0), b"\xb0", success),  # Truncated POLICY header in the preceding arm.
            policy_if(byte(1), b"", truncated_const) + success,
            bytes.fromhex("b0 00 fd 00 00") + success,  # Nonminimal CONST length.
            bytes.fromhex("b0 14 11 01 01") + success,  # Missing false arm.
            bytes.fromhex("bf 15"),  # MOVE to the result stack requires a source.
            bytes.fromhex("ce"),  # VERIFY_EQUAL on r14 requires a right-hand operand.
            bytes.fromhex("50 02 01"),  # REPEAT at destination zero requires a body.
        ):
            with self.subTest(code=code.hex()), self.assertRaises(ScriptFailure):
                run_program(code)

    def test_framed_operand_checked_only_on_execution(self):
        # A vector selector occupies one byte even if the VM cannot resolve it.
        join = emit(Op.JOIN, 0, 1, 0xf0)
        with self.assertRaisesRegex(ScriptFailure, "invalid operand selector"):
            run_program(join)
        self.assertEqual(run_program(join + b"\xf0").decoded_positions, 0)

    def test_byte_operation_wire_framing(self):
        for op, number, arity in (
            (PolicyOp.XOR, 0x25, 2), (PolicyOp.AND, 0x26, 2), (PolicyOp.OR, 0x27, 2),
            (PolicyOp.INVERT, 0x28, 1), (PolicyOp.BYTEREV, 0x29, 1),
        ):
            with self.subTest(op=op):
                code = policy_op(op, STACK_DEST, *([0xf0] * arity))
                self.assertEqual(code, bytes([0xbf, number]) + b"\xf0" * arity)
                # A marker in a selector is operand data. A missing selector is
                # a framing error even in a skipped arm preceding a real SUCCESS.
                self.assertEqual(run_program(policy_if(byte(1), b"", code)).decoded_positions, 1)
                with self.assertRaisesRegex(ScriptFailure, "invalid operand selector"):
                    run_program(code)
                with self.assertRaises(ScriptFailure):
                    run_program(policy_if(byte(1), b"", code[:-1]) + b"\xf0")

    def test_greatrsi_masked_winternitz_chain(self):
        # Winternitz.Test.one, lane 0. The recursive chain applies masks 14..0.
        seed, masks, state, mask = range(4)
        table = b"".join(bytes(range(7 + i, 39 + i)) for i in reversed(range(15)))
        endpoint = bytes.fromhex("f5e2b85e6b4b660d9a8382114de07ed5bfb1409275b9ca7ab24f9045ae111060")
        code = b"".join((
            policy_const(seed, bytes(range(3, 35))), policy_const(masks, table),
            emit(Op.READ, state, 32),
            static_repeat(15,
                emit(Op.SLICE, mask, BYTE_UNITS | INDEX_BY_ITERATION | masks, 0, 32, 32),
                policy_op(PolicyOp.XOR, state, state, mask),
                emit(Op.HASH, state, 32, 2, seed, state)),
            expected(state, endpoint),
        ))
        run_program(code, bytes(range(32)))
        with self.assertRaisesRegex(ScriptFailure, "equality failed"):
            run_program(code, bytes(32))

    def test_mul_framing_and_tariff(self):
        # Every primary destination is assigned. The high destination and
        # both selectors must fit even when the instruction would be skipped.
        for header in range(0xb0, 0xc0):
            with self.subTest(header=header), self.assertRaises(ScriptFailure):
                run_program(bytes([header, 0x20]))
        wire = bytes.fromhex("b0 20 01 12 13")
        self.assertEqual(policy_op(PolicyOp.MUL, 0, 1, byte(2), byte(3)), wire)
        result = run_program(wire)
        self.assertEqual((result.decoded_positions, result.budget_spent), (1, 2))
        for cut in (3, 4):
            with self.subTest(cut=cut), self.assertRaises(ScriptFailure):
                run_program(policy_if(byte(1), b"", wire[:cut]) + b"\xf0")
        # A SUCCESS-valued byte may appear in each operand position without
        # turning the leaf into a success. The selected instruction rejects it.
        for position in (2, 3, 4):
            invalid = bytearray(wire)
            invalid[position] = 0xf0
            with self.subTest(position=position):
                self.assertEqual(run_program(policy_if(byte(1), b"", invalid)).decoded_positions, 1)
                with self.assertRaises(ScriptFailure):
                    run_program(invalid)

    def test_mul_halves_and_source_aliases(self):
        minimum = -(1 << 63)
        maximum = (1 << 63) - 1
        for left, right, high, low in (
            (-1, -1, -2, 1),
            (minimum, -1, maximum, minimum),
            (maximum, 2, 0, -2),
            (1 << 32, 1 << 32, 1, 0),
        ):
            with self.subTest(left=left, right=right):
                code = (policy_const(0, scalar_word(left)) + policy_const(1, scalar_word(right))
                        + policy_op(PolicyOp.MUL, 1, 0, 0, 1))
                run_program(code + expected(0, scalar_word(high)) + expected(1, scalar_word(low)))
        for value in (encode_script_num(1 << 63), encode_script_num(minimum - 1), bytes(10)):
            with self.subTest(value=value.hex()), self.assertRaises(ScriptFailure):
                run_program(policy_const(0, value) + policy_op(PolicyOp.MUL, 0, 1, byte(0), 0))

    def test_mul_destination_order(self):
        same = policy_op(PolicyOp.MUL, 0, 0, byte(2), byte(3))
        run_program(same + expected(0, scalar_word(6)))
        both = policy_op(PolicyOp.MUL, STACK_DEST, STACK_DEST, 0, 0)
        pop = policy_op(PolicyOp.TAKE, 0, byte(0))
        run_program(policy_const(0, scalar_word(-1)) + both
                    + pop + expected(0, scalar_word(1)) + pop + expected(0, scalar_word(-2)))

    def test_mul_stack_limit(self):
        push = policy_const(STACK_DEST, b"")
        fill = static_repeat(4, static_repeat(250, push))
        pop = policy_op(PolicyOp.TAKE, 0, byte(0))
        both = policy_op(PolicyOp.MUL, STACK_DEST, STACK_DEST, byte(0), byte(0))
        drain = static_repeat(4, static_repeat(250, pop))
        annex = b"\x50" + bytes(3000)
        run_program(fill + pop + pop + both + drain, annex=annex)
        with self.assertRaisesRegex(ScriptFailure, "1000"):
            run_program(fill + pop + both + drain, annex=annex)

    def test_success_requires_authenticated_leaf_and_one_stream_item(self):
        success = b"\xf0"
        tx = make_p2mr_transaction(success, leaf_version=STACK_LEAF_VERSION)
        with self.assertRaisesRegex(ScriptFailure, "commitment"):
            execute_register(success * 2, (b"",), tx.control_block, sighash_context=tx.context)
        for arguments in ((), (b"", b""), (bytes(240), b"x")):
            with self.subTest(count=len(arguments)), self.assertRaisesRegex(ScriptFailure, "exactly one"):
                execute_register(success, arguments, tx.control_block, sighash_context=tx.context)
        # Three items: their count, the five-byte stream length, a one-byte
        # program with its length, and a 33-byte control block with its length.
        largest = bytes(MAX_BLOCK_WEIGHT - (1 + 5 + 2 + 34))
        self.assertEqual(run_program(success, largest).budget_spent, 0)
        with self.assertRaisesRegex(ScriptFailure, "block weight"):
            run_program(success, largest + b"x")

    def test_stream_above_historical_page_limit(self):
        code = static_repeat(4, static_repeat(251, emit(Op.READ, 0, 240)))
        payload = bytes(4 * 251 * 240)
        self.assertGreater(run_program(code, payload).decoded_positions, 1000)
        with self.assertRaisesRegex(ScriptFailure, "exhausted"):
            run_program(code, payload[:-1])
        with self.assertRaisesRegex(ScriptFailure, "unconsumed"):
            run_program(code, payload + b"x")

    def test_success_nesting_limits(self):
        body = b"\xf0"
        for _ in range(32):
            body = policy_if(byte(1), b"", body)
        for _ in range(4):
            body = static_repeat(2, body)
        self.assertEqual(run_program(body).decoded_positions, 0)
        for invalid in (static_repeat(2, body), policy_if(byte(1), b"", body)):
            with self.subTest(header=invalid[0]), self.assertRaises(ScriptFailure):
                run_program(invalid)

    def test_reserved_timelock_modes_continue_execution(self):
        for operation in (0x1e, 0x1f):
            with self.subTest(operation=operation):
                reserved = bytes([0xb0, operation, 0xff])
                result = run_program(reserved)
                self.assertEqual((result.decoded_positions, result.budget_spent), (1, 1))
                with self.assertRaises(ScriptFailure):
                    run_program(reserved + policy_op(PolicyOp.VERIFY, 0, byte(0)))
                with self.assertRaises(ScriptFailure):
                    run_program(reserved, b"unused witness")

    def test_reserved_timelock_framing(self):
        truncated = bytes.fromhex("b0 1e")
        for invalid in (
            policy_if(byte(1), b"", truncated),
            policy_if(byte(1), truncated, b"\x00"),
        ):
            with self.subTest(invalid=invalid.hex()), self.assertRaises(ScriptFailure):
                run_program(invalid)

    def test_vector_traversal_rounds_within_each_instruction(self):
        push = policy_const(STACK_DEST, b"")
        for pushed, selectors, traversal in (
            (0, (), 0),
            (0, (0,) * 4, 2),
            (7, (stack_items(7), 0), 2),
            (8, (stack_items(8), 0), 3),
            (8, (0,) * 8 + (stack_items(8),), 4),
        ):
            with self.subTest(pushed=pushed, selectors=selectors):
                # Empty strings count as segments. An empty JOIN output has no copy charge.
                join = emit(Op.JOIN, 0, len(selectors), *selectors)
                result = run_program(push * pushed + join)
                self.assertEqual(result.budget_spent, pushed + 1 + traversal)
        # The second instruction begins a fresh vector.
        self.assertEqual(run_program(emit(Op.JOIN, 0, 1, 0) * 2).budget_spent, 6)
        with self.assertRaisesRegex(ScriptFailure, "too many segments"):
            run_program(push * 64 + emit(Op.JOIN, 0, 2, 0, stack_items(64)))

    def test_rounded_vector_funding_boundary(self):
        loop = static_repeat(96, emit(Op.JOIN, 0, 4, 0, 0, 0, 0) * 4)
        # Each of the 384 joins costs three units. REPEAT costs four.
        annex = b"\x50" + bytes(59)
        result = run_program(loop, annex=annex)
        self.assertEqual((result.budget_spent, result.budget_remaining), (1156, 0))
        with self.assertRaisesRegex(ScriptFailure, "budget"):
            run_program(loop, annex=annex[:-1])

    def test_only_selected_branch_reads_witness_and_updates_registers(self):
        left = policy_arg(1) + expected(1, b"left")
        right = policy_const(1, b"right")
        code = policy_arg(0) + policy_if(0, left, right) + policy_arg(2) + emit(Op.VERIFY_EQUAL, 1, 2)
        run_program(code, argument(b"\x01") + argument(b"left") + argument(b"left"))
        run_program(code, argument(b"") + argument(b"right"))
        for flag in (b"\x00", b"\x80", b"\x02", b"\x01\x00"):
            with self.subTest(flag=flag), self.assertRaises(ScriptFailure):
                run_program(code, argument(flag) + argument(b"right"))

    def test_witness_and_branch_lengths(self):
        for size in (0, 252, 253, 520):
            with self.subTest(size=size):
                code = policy_arg(0) + policy_op(PolicyOp.SIZE, 1, 0) + expected(1, scalar_word(size))
                run_program(code, argument(bytes(size)))
        for payload in (b"", b"\xfd", b"\xfd\x01\x00x", b"\x02x", argument(bytes(521))):
            with self.subTest(length=len(payload)), self.assertRaises(ScriptFailure):
                run_program(policy_arg(0), payload)
        # Both CompactSize lengths precede the two bodies and must fit the program.
        header = bytes([0xB0, PolicyOp.IF, byte(1)])
        for lengths in (b"\x00", b"\xfd\x00\x00\x00", b"\x00\xfd\x00\x00", b"\x00\x01"):
            with self.subTest(lengths=lengths), self.assertRaises(ScriptFailure):
                run_program(header + lengths)

    def test_sighash_position_and_register(self):
        prefix = policy_const(0, b"payload")
        check = emit(Op.READ, 1, 32) + emit(Op.VERIFY_EQUAL, 0, 1)
        body = emit(Op.READ, 0, 1) + emit(Op.SIGHASH, 0, 0x50) + check
        code = prefix + static_repeat(2, body) + emit(Op.SIGHASH, 0, 0x41) + check
        tx = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION)
        position = len(prefix) + 3 + 2
        first = tx.context.digest(code, position, 1)
        last = tx.context.digest(code, position + len(body) - 2, 1)
        run_program(code, (b"\x01" + first) * 2 + last)
        with self.assertRaises(ScriptFailure):
            run_program(code, (b"\x01" + first) * 2 + first)

    def test_sighash_register_requires_one_valid_type(self):
        for value in (b"", b"\x00\x01", b"\x40", b"\x80", b"\x10"):
            with self.subTest(value=value), self.assertRaises(ScriptFailure):
                run_program(policy_const(1, value) + emit(Op.SIGHASH, 0, 0x11))

    def test_repeat_last_ordinal(self):
        for last in (0, 1, 255):
            with self.subTest(last=last):
                # READ r0 1; VERIFY_EQUAL r0 i
                code = bytes([0x50, last, 4, 0, 1, 0xc0, 0x30])
                stream = bytes(range(last + 1))
                self.assertEqual(run_program(code, stream).budget_spent, 2 + 3 * (last + 1))
                with self.assertRaises(ScriptFailure):
                    run_program(code, stream[:-1])
                with self.assertRaises(ScriptFailure):
                    run_program(code, stream + b"\x00")

    def test_branches_and_repeats_share_one_meter(self):
        loop = static_repeat(100, emit(Op.VERIFY_EQUAL, 0, 0) * 5)
        branch = policy_if(byte(1), loop, b"")
        run_program(loop)
        run_program(branch)
        with self.assertRaisesRegex(ScriptFailure, "budget"):
            run_program(loop + branch)
        run_program(loop + branch, annex=b"\x50" + bytes(100))

    def test_conditional_depth(self):
        code = b""
        for _ in range(32):
            code = policy_if(byte(1), code, b"")
        annex = b"\x50" + bytes(2048)
        run_program(code, annex=annex)
        with self.assertRaises(ScriptFailure):
            run_program(policy_if(byte(1), code, b""), annex=annex)

    def test_stack_order_and_alternate_stack(self):
        code = b"".join((
            policy_const(STACK_DEST, b"A"), policy_const(STACK_DEST, b"B"), policy_const(STACK_DEST, b"C"),
            policy_op(PolicyOp.DEPTH, 0), expected(0, scalar_word(3)),
            policy_op(PolicyOp.PEEK, 0, byte(1)), expected(0, b"B"),
            policy_op(PolicyOp.TAKE, 0, byte(2)), expected(0, b"A"),
            policy_op(PolicyOp.TOALT, 0, 0),
            policy_op(PolicyOp.DEPTH, 0), expected(0, scalar_word(2)),
            policy_op(PolicyOp.TAKE, 0, byte(0)), expected(0, b"C"),
            policy_op(PolicyOp.TAKE, 0, byte(0)), expected(0, b"B"),
            policy_op(PolicyOp.FROMALT, 0), expected(0, b"A"),
        ))
        run_program(code)
        for bad in (
            policy_op(PolicyOp.TOALT, 0, byte(1)),
            policy_op(PolicyOp.FROMALT, STACK_DEST),
            policy_const(STACK_DEST, b"A") + policy_op(PolicyOp.PEEK, 0, byte(1)),
            policy_const(STACK_DEST, b"A") + policy_const(1, b"\x81") + policy_op(PolicyOp.TAKE, 0, 1),
        ):
            with self.subTest(bad=bad.hex()), self.assertRaises(ScriptFailure):
                run_program(bad)

    def test_wide_stack_index_and_timelock_amount(self):
        # An eight-byte word indexes the top element. TIMELOCK keeps
        # its separate minimal, five-byte amount encoding.
        wide_zero = policy_const(1, scalar_word(0))
        code = (policy_const(STACK_DEST, b"A") + wide_zero
                + policy_op(PolicyOp.PEEK, 0, 1) + expected(0, b"A")
                + policy_op(PolicyOp.TAKE, 0, 1) + expected(0, b"A"))
        run_program(code)
        with self.assertRaises(ScriptFailure):
            run_program(wide_zero + bytes.fromhex("b0 11 01"))

    def test_taking_a_deeper_item_pays_for_shifted_slots(self):
        fill = static_repeat(10, policy_op(PolicyOp.MOVE, STACK_DEST, byte(1)))
        def measured(op, index):
            remaining = 9 if op == PolicyOp.TAKE else 10
            drain = static_repeat(remaining, policy_op(PolicyOp.TAKE, 0, byte(0)))
            return run_program(fill + policy_op(op, 0, byte(index)) + drain).budget_spent
        self.assertEqual(measured(PolicyOp.TAKE, 9) - measured(PolicyOp.TAKE, 0), 9)
        self.assertEqual(measured(PolicyOp.PEEK, 9), measured(PolicyOp.PEEK, 0))
