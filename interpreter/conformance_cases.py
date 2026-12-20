"""Instruction boundaries and value lifetimes specific to the native port."""

from hashlib import sha256
import unittest

from indexed_hash import merkle_path
from register_fips205 import ITERATION, NEXT_ITEM, byte, emit, static_repeat, zeros
from register_policy import PolicyOp, VALUE_ARITY, WordFormat, value_op, word
from inline_repeat import compact_size
from register_vm import Op, STACK_DEST, hash_widths, policy_const, policy_if, policy_op, stack_items
from script_vm import ScriptFailure, encode_script_num
from test_register_control import expected, run_program


class InstructionCases(unittest.TestCase):
    def test_word_marshalling(self):
        for n in (0, 128, 252, 253, 65535, 65536, (1 << 32) - 1, 1 << 32, (1 << 64) - 1):
            encoded = compact_size(n)
            load = policy_op(PolicyOp.LOADCOMPACT, 0)
            pack = policy_op(PolicyOp.PACKCOMPACT, 0, 0)
            run_program(load + expected(0, word(n)) + pack + expected(0, encoded), encoded)
        for wire in (b"\xfd", b"\xfd\xfc\0", b"\xfe\xff\xff\0\0", b"\xff" + bytes(8)):
            with self.subTest(wire=wire), self.assertRaises(ScriptFailure):
                run_program(policy_op(PolicyOp.LOADCOMPACT, 0), wire)
        run_program(policy_op(PolicyOp.LOAD32, 0) + expected(0, word(0xfedcba98)), bytes.fromhex("98badcfe"))
        for fmt, n, encoded in ((WordFormat.SCRIPTNUM, -(1 << 63), bytes(7) + b"\x80\x80"),
                                (WordFormat.SCRIPTNUM, 128, b"\x80\0"),
                                (WordFormat.UNSIGNED_BE, 0, b""),
                                (WordFormat.UNSIGNED_LE, 256, b"\0\1")):
            unpack = policy_op(PolicyOp.UNPACK, 0, 0, fmt)
            pack = policy_op(PolicyOp.PACK, 0, 0, fmt)
            run_program(policy_const(0, encoded) + unpack + expected(0, word(n)) + pack + expected(0, encoded))
        for data, fmt in ((b"\x80", 0), (b"\0", 0), (bytes(9), 1), (b"", 3)):
            with self.subTest(data=data, fmt=fmt), self.assertRaises(ScriptFailure):
                run_program(policy_const(0, data) + policy_op(PolicyOp.UNPACK, 0, 0, fmt))

    def test_if_checks_full_lengths_before_narrowing(self):
        # Both arms may be empty at the reader limit. A skipped arm of
        # length 2**32 would appear empty after a premature uint32_t cast.
        for condition in (byte(1), zeros(0)):
            run_program(policy_if(condition, b""))
            header = policy_op(PolicyOp.IF, 0, condition)
            for size in (1 << 32, (1 << 64) - 1):
                yes, no = (0, size) if condition == byte(1) else (size, 0)
                with self.subTest(yes=yes, no=no), self.assertRaises(ScriptFailure):
                    run_program(header + compact_size(yes) + compact_size(no))

    def test_resume_after_arm_larger_than_64k(self):
        skipped = policy_const(0, bytes(512)) * 128
        read = emit(Op.READ, 0, 1)
        branch = policy_if(zeros(0), skipped, read + expected(0, b"x"))
        run_program(branch + read + expected(0, b"y"), b"xy")

    def test_outer_ordinal_after_nested_repeat_and_if(self):
        append_ordinal = emit(Op.JOIN, 1, 2, 1, ITERATION)
        second_iteration = policy_op(PolicyOp.NUMEQUAL, 0, ITERATION, byte(1))
        yes = static_repeat(3, append_ordinal) + append_ordinal
        loop = static_repeat(2, second_iteration, policy_if(0, yes, append_ordinal), append_ordinal)
        # The first iteration takes the false arm. The second restores ordinal
        # one twice: at the end of the inner loop and at the end of its IF.
        run_program(loop + expected(1, bytes((0, 0, 0, 1, 2, 1, 1))))

    def test_repeat_last_ordinal(self):
        for last in (0, 1, 255):
            with self.subTest(last=last):
                # READ r0 1; VERIFY_EQUAL r0 i
                code = bytes([0x50, last, 4, 0, 1, 0xc0, 0x30])
                run_program(code, bytes(range(last + 1)))

    def test_policy_values_and_register_aliases(self):
        for op, arity in VALUE_ARITY.items():
            for a, b in ((b"", b"\x80"), (b"\x82", b"\x01"), (b"\x80\0", b"\x81")):
                with self.subTest(op=op, a=a, b=b):
                    if op in (PolicyOp.ADD, PolicyOp.SUB, PolicyOp.NUMEQUAL, PolicyOp.LT):
                        a, b = word(int.from_bytes(a, "big")), word(int.from_bytes(b, "big"))
                    inputs = (a, b)[:arity]
                    code = policy_const(0, a) + policy_const(1, b)
                    value = value_op(op, inputs, lambda _: None)
                    run_program(code + policy_op(op, 0, *range(arity)) + expected(0, value))

    def test_full_size_operands_in_one_instruction(self):
        value = bytes(range(256)) * 2
        full_cell = policy_const(0, value + bytes(8))
        equal = policy_op(PolicyOp.EQUAL, 1, 0, 0)
        run_program(full_cell + equal + policy_op(PolicyOp.VERIFY, 0, 1))

        # Two reads of the same external register must both remain valid
        # until HASH finishes, including when that register is the result.
        hash_pair = emit(Op.HASH, 0, 32, 2, 0, 0)
        run_program(policy_const(0, value) + hash_pair + expected(0, sha256(value * 2).digest()))
        with self.assertRaises(ScriptFailure):
            run_program(full_cell + emit(Op.HASH, 0, 32, 3, 0, 0, 0))

    def test_word_extrema(self):
        modulus = 1 << 64
        sign = 1 << 63

        # Read both operands before writing aliased destinations.
        for x, y in ((sign, sign), (sign - 1, 2), (modulus - 1, modulus - 1),
                     (0xffffffff00000001, 0x00000001ffffffff)):
            with self.subTest(x=x, y=y):
                inputs = policy_const(0, word(x)) + policy_const(1, word(y))
                product = policy_op(PolicyOp.MUL, 0, 1, 0, 1)
                run_program(inputs + product + expected(1, word(x * y >> 64))
                            + expected(0, word(x * y)))
        add = policy_op(PolicyOp.ADD, 0, 0, byte(1))
        run_program(policy_const(0, word(sign - 1)) + add + expected(0, word(sign)))
        run_program(policy_const(0, word(0)) + add + expected(0, word(1)))
        for invalid in (encode_script_num(sign), encode_script_num(-sign - 1), bytes(10)):
            with self.subTest(invalid=invalid), self.assertRaises(ScriptFailure):
                run_program(policy_const(0, invalid) + add)

    def test_stack_order_after_take_reuse_and_altstack(self):
        # Reuse the middle slot, then alternate stack-group consumption and
        # allocation. Each distinct byte must survive in the prescribed order.
        code = b"".join(policy_const(STACK_DEST, bytes((i,))) for i in range(8))
        code += policy_op(PolicyOp.TAKE, 0, byte(3)) + expected(0, b"\x04")
        code += policy_op(PolicyOp.TOALT, 0, 0) + policy_const(STACK_DEST, b"\x08")
        code += emit(Op.JOIN, STACK_DEST, 2, stack_items(3), stack_items(2))
        code += policy_op(PolicyOp.FROMALT, STACK_DEST)
        code += emit(Op.JOIN, 1, 1, stack_items(5))
        run_program(code + expected(1, bytes((0, 1, 2, 6, 7, 8, 3, 5, 4))))

    def test_chain_prefix_and_full_message_counts(self):
        width, size, start, end = 3, 24, 1, 11
        a, b, value = bytes(range(53)), bytes(range(77)), bytes(range(size))
        code = policy_const(1, a) + policy_const(2, b) + policy_const(0, value)
        code += emit(Op.CHAIN, 0, 0, byte(start), end, hash_widths(width, size), 2, 1, 2)
        for j in range(start, end):
            value = sha256(a + b + j.to_bytes(width, "big") + value).digest()[:size]
        result = run_program(code + expected(0, value))
        self.assertEqual((result.hash_calls, result.hash_compression_blocks), (10, 30))

        def zero_rounds(count):
            return emit(Op.CHAIN, 0, byte(0), byte(0), 0, hash_widths(1, 1), count, *([zeros(0)] * count))
        run_program(zero_rounds(62) + expected(0, b"\x00"))
        with self.assertRaises(ScriptFailure):
            run_program(zero_rounds(63))

        for length in (502, 503):
            # Includes a one-byte counter and one-byte state for a maximum 1024-byte message.
            prefix = policy_const(1, bytes(520)) + policy_const(2, bytes(length))
            zero = emit(Op.CHAIN, 0, byte(0), byte(0), 0, hash_widths(1, 1), 2, 1, 2)
            if length == 502:
                run_program(prefix + zero)
            else:
                with self.assertRaises(ScriptFailure):
                    run_program(prefix + zero)

    def test_path_full_width_index_and_depth(self):
        width, size = 8, 16
        index = (1 << 64) - 3
        prefix, node = b"prefix", bytes(range(size))
        for depth, hash_leaf in ((0, False), (0, True), (67, True)):
            with self.subTest(depth=depth, hash_leaf=hash_leaf):
                siblings = [bytes([i]) * size for i in range(depth)]
                root, = merkle_path((prefix,), index, node, siblings, width, size,
                                    hash_leaf=hash_leaf).values
                code = policy_const(0, prefix) + policy_const(1, index.to_bytes(8, "big"))
                code += emit(Op.PATH, 0, 0, 1, depth | (128 if hash_leaf else 0),
                             hash_widths(width, size), NEXT_ITEM)
                run_program(code + expected(0, root), node + b"".join(siblings))

    def test_maximum_size_alternating_full_stacks(self):
        value = bytes(range(256)) * 2 + bytes(8)
        # Drain all 1000 slots into the alternate stack in pairs of operations,
        # then reuse each returned slot, checking its entire 520-byte payload.
        code = policy_const(0, value)
        code += static_repeat(4, static_repeat(250, policy_op(PolicyOp.MOVE, STACK_DEST, 0)))
        shift = policy_op(PolicyOp.TAKE, 1, byte(0)) + policy_op(PolicyOp.TOALT, 0, 1)
        code += static_repeat(4, static_repeat(250, shift))
        pop = policy_op(PolicyOp.FROMALT, 1) + emit(Op.VERIFY_EQUAL, 0, 1)
        code += static_repeat(4, static_repeat(250, pop))
        run_program(code, annex=b"\x50" + bytes(400_000))
