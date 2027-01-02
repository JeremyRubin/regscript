"""Instruction boundaries and value lifetimes specific to the native port."""

from hashlib import sha256
import unittest

from fips205_spend import make_p2mr_transaction
from indexed_hash import merkle_path
from register_deque import BankOp, bank_op, bank_source, deque_program
from register_encoding import (branch, chain, constant, hash_segments, join_bits, join_segments, path,
                               policy_op, verify, verify_equal, zeros)
from register_fips205 import ITERATION, NEXT_ITEM, byte, emit, static_repeat
from register_policy import PolicyOp, WordFormat, byte_op, word
from inline_repeat import compact_size
from register_vm import DEQUE_LEAF_VERSION, Op, STACK_DEST, execute_register, hash_widths, stack_items
from script_vm import ScriptFailure, encode_script_num


def run_program(body, payload=b"", annex=None):
    code = deque_program([], body)
    tx = make_p2mr_transaction(code, annex, leaf_version=DEQUE_LEAF_VERSION)
    return execute_register(code, [payload], tx.control_block, sighash_context=tx.context, annex=annex)


class InstructionCases(unittest.TestCase):
    def test_word_marshalling(self):
        for n in (0, 128, 252, 253, 65535, 65536, (1 << 32) - 1, 1 << 32, (1 << 64) - 1):
            encoded = compact_size(n)
            load = policy_op(PolicyOp.LOADCOMPACT, 0)
            pack = policy_op(PolicyOp.PACKCOMPACT, 0, 0)
            run_program(load + verify_equal(0, word(n)) + pack + verify_equal(0, encoded), encoded)
        for wire in (b"\xfd", b"\xfd\xfc\0", b"\xfe\xff\xff\0\0", b"\xff" + bytes(8)):
            with self.subTest(wire=wire), self.assertRaises(ScriptFailure):
                run_program(policy_op(PolicyOp.LOADCOMPACT, 0), wire)
        run_program(policy_op(PolicyOp.LOAD32, 0) + verify_equal(0, word(0xfedcba98)), bytes.fromhex("98badcfe"))
        for fmt, n, encoded in ((WordFormat.SCRIPTNUM, -(1 << 63), bytes(7) + b"\x80\x80"),
                                (WordFormat.SCRIPTNUM, 128, b"\x80\0"),
                                (WordFormat.UNSIGNED_BE, 0, b""),
                                (WordFormat.UNSIGNED_LE, 256, b"\0\1")):
            unpack = policy_op(PolicyOp.UNPACK, 0, 0, fmt)
            pack = policy_op(PolicyOp.PACK, 0, 0, fmt)
            run_program(constant(0, encoded) + unpack + verify_equal(0, word(n)) + pack + verify_equal(0, encoded))
        with self.assertRaises(ValueError):
            policy_op(PolicyOp.UNPACK, 0, 0, 3)
        for data, fmt in ((b"\x80", 0), (b"\0", 0), (bytes(9), 1)):
            with self.subTest(data=data, fmt=fmt), self.assertRaises(ScriptFailure):
                run_program(constant(0, data) + policy_op(PolicyOp.UNPACK, 0, 0, fmt))

    def test_if_checks_full_lengths_before_narrowing(self):
        # Both arms may be empty at the reader limit. A skipped arm of
        # length 2**32 would appear empty after a premature uint32_t cast.
        for condition in (byte(1), zeros(0)):
            run_program(branch(condition, b""))
            header = bytes([0x53, condition])
            for size in (1 << 32, (1 << 64) - 1):
                yes, no = (0, size) if condition == byte(1) else (size, 0)
                with self.subTest(yes=yes, no=no), self.assertRaises(ScriptFailure):
                    run_program(header + compact_size(yes) + compact_size(no))

    def test_resume_after_arm_larger_than_64k(self):
        skipped = constant(0, bytes(512)) * 128
        read = emit(Op.READ, 0, 1)
        conditional = branch(zeros(0), skipped, read + verify_equal(0, b"x"))
        run_program(conditional + read + verify_equal(0, b"y"), b"xy")

    def test_outer_ordinal_after_nested_repeat_and_if(self):
        append_ordinal = emit(Op.JOIN, 1, 2, 1, ITERATION)
        second_iteration = policy_op(PolicyOp.NUMEQUAL, 0, ITERATION, byte(1))
        yes = static_repeat(3, append_ordinal) + append_ordinal
        loop = static_repeat(2, second_iteration, branch(0, yes, append_ordinal), append_ordinal)
        # The first iteration takes the false arm. The second restores ordinal
        # one twice: at the end of the inner loop and at the end of its IF.
        run_program(loop + verify_equal(1, bytes((0, 0, 0, 1, 2, 1, 1))))

    def test_repeat_last_ordinal(self):
        for last in (0, 1, 255):
            with self.subTest(last=last):
                # READ r0 1; VERIFY_EQUAL r0 i
                code = bytes([0x50, last, 4, 0, 1, 0xc0, 0x30])
                run_program(code, bytes(range(last + 1)))

    def test_dispatch_only_policy_work(self):
        setup = constant(0, b"\xff" * 520)
        def execution_ticks(body):
            scan = (len(deque_program([], body)) + 7) // 8
            return run_program(body).budget_spent - scan

        base = execution_ticks(setup)
        self.assertEqual(execution_ticks(setup + join_segments(0, 0)), base + 1)
        push = join_segments(STACK_DEST, 0)
        self.assertEqual(execution_ticks(setup + push + join_segments(1, bank_source(0, 0))), base + 2)
        # Even a one-item pop pays both traversal charges and output work.
        self.assertEqual(execution_ticks(setup + push + join_segments(1, stack_items(1))), base + 2 + 2 + 65)
        self.assertEqual(execution_ticks(join_segments(1, zeros(0), framed=True)), 1 + 2 + 1)
        for op in (PolicyOp.NOT, PolicyOp.VERIFY, PolicyOp.BOOLAND, PolicyOp.BOOLOR,
                   PolicyOp.XOR, PolicyOp.AND, PolicyOp.OR, PolicyOp.INVERT, PolicyOp.BYTEREV):
            with self.subTest(op=op):
                unary = op in (PolicyOp.NOT, PolicyOp.INVERT, PolicyOp.BYTEREV)
                args = (0,) if unary else (0, 0)
                body = verify(0) if op == PolicyOp.VERIFY else policy_op(op, 1, *args)
                self.assertEqual(execution_ticks(setup + body), base + 1)

    def test_boolean_short_circuit_still_resolves_both_operands(self):
        for op, first in ((PolicyOp.BOOLAND, 0), (PolicyOp.BOOLOR, 1)):
            with self.subTest(op=op), self.assertRaises(ScriptFailure):
                run_program(policy_op(op, 0, byte(first), bank_source(0, 0)))

    def test_policy_values_and_register_aliases(self):
        last = bytes(519) + b"\x80"
        pattern = bytes(range(256)) * 2 + bytes(range(8))
        for a, b in ((b"", b"\x80"), (b"\x82", b"\x01"), (b"\x80\0", b"\x81"),
                     (bytes(520), last), (last, last), (bytes(511), bytes(520)),
                     (pattern, pattern[9:]), (pattern[9:], pattern)):
            inputs = constant(0, a) + constant(1, b)
            for op, result in ((PolicyOp.EQUAL, a == b), (PolicyOp.BOOLAND, any(a) and any(b)),
                               (PolicyOp.BOOLOR, any(a) or any(b)), (PolicyOp.NOT, not any(a))):
                args = (0,) if op == PolicyOp.NOT else (0, 1)
                run_program(inputs + policy_op(op, 0, *args) + verify_equal(0, word(result)))
            for op in (PolicyOp.INVERT, PolicyOp.BYTEREV, PolicyOp.SIZE,
                       PolicyOp.XOR, PolicyOp.AND, PolicyOp.OR):
                args = (0,) if op in (PolicyOp.INVERT, PolicyOp.BYTEREV, PolicyOp.SIZE) else (0, 1)
                value = word(len(a)) if op == PolicyOp.SIZE else byte_op(op, (a, b)[:len(args)])
                run_program(inputs + policy_op(op, 0, *args) + constant(2, value) + verify_equal(0, 2))

        run_program(constant(0, last) + verify(0))
        with self.assertRaises(ScriptFailure):
            run_program(constant(0, bytes(520)) + verify(0))
        # Both sources and the destination may name the same full register.
        run_program(constant(0, pattern) + policy_op(PolicyOp.XOR, 0, 0, 0)
                    + constant(1, bytes(520)) + verify_equal(0, 1))

    def test_join_bits_scan_width(self):
        code = join_bits(0, byte(1), byte(2), 8, 2)
        run_program(code + verify_equal(0, b"\x01\x02"))
        with self.assertRaises(ScriptFailure):
            run_program(code[:-1])

    def test_full_size_operands_in_one_instruction(self):
        value = bytes(range(256)) * 2
        full_cell = constant(0, value + bytes(8))
        equal = policy_op(PolicyOp.EQUAL, 1, 0, 0)
        run_program(full_cell + equal + verify(1))

        # HASH must read the original cell each time, even when the
        # preimage exceeds the external scratch and aliases the result.
        hash_pair = hash_segments(0, 32, 0, 0)
        run_program(constant(0, value) + hash_pair + verify_equal(0, sha256(value * 2).digest()))
        run_program(full_cell + hash_segments(0, 32, 0, 0, 0)
                    + verify_equal(0, sha256((value + bytes(8)) * 3).digest()))

    def test_word_byte_order(self):
        # Use raw byte strings here so a matching change to the assembler
        # and interpreter cannot hide a reversal at the word boundary.
        one = policy_op(PolicyOp.ADD, 0, 0x10, 0x11)
        run_program(one + verify_equal(0, b"\x01" + bytes(7))
                    + policy_op(PolicyOp.AND, 0, 0, 0x11) + verify(0))
        run_program(constant(0, bytes.fromhex("ff00000000000000"))
                    + policy_op(PolicyOp.ADD, 0, 0, 0x11)
                    + verify_equal(0, bytes.fromhex("0001000000000000")))

    def test_word_extrema(self):
        modulus = 1 << 64
        sign = 1 << 63

        # Read both operands before writing aliased destinations.
        for x, y in ((sign, sign), (sign - 1, 2), (modulus - 1, modulus - 1),
                     (0xffffffff00000001, 0x00000001ffffffff)):
            with self.subTest(x=x, y=y):
                inputs = constant(0, word(x)) + constant(1, word(y))
                for op, result in ((PolicyOp.ADD, x + y), (PolicyOp.SUB, x - y),
                                   (PolicyOp.NUMEQUAL, x == y), (PolicyOp.LT, x < y)):
                    run_program(inputs + policy_op(op, 0, 0, 1) + verify_equal(0, word(result)))
                product = bytes([0xb0, 0xb1, 0, 1])  # MUL r0 r1 r0 r1
                run_program(inputs + product + verify_equal(1, word(x * y >> 64))
                            + verify_equal(0, word(x * y)))
        add = policy_op(PolicyOp.ADD, 0, 0, byte(1))
        run_program(constant(0, word(sign - 1)) + add + verify_equal(0, word(sign)))
        run_program(constant(0, word(0)) + add + verify_equal(0, word(1)))
        for invalid in (encode_script_num(sign), encode_script_num(-sign - 1), bytes(10)):
            with self.subTest(invalid=invalid), self.assertRaises(ScriptFailure):
                run_program(constant(0, invalid) + add)

    def test_bank_order_after_popfront_and_join(self):
        code = b"".join(constant(STACK_DEST, bytes((i,))) for i in range(8))
        code += bank_op(BankOp.POPFRONT, 0, 0) + verify_equal(0, b"\x00")
        code += constant(STACK_DEST, b"\x08")
        code += emit(Op.JOIN, STACK_DEST, 2, stack_items(3), stack_items(2))
        code += bank_op(BankOp.PUSH, 0, 0)
        code += emit(Op.JOIN, 1, 1, stack_items(5))
        run_program(code + verify_equal(1, bytes((1, 2, 3, 6, 7, 8, 4, 5, 0))))

    def test_chain_prefix_and_full_message_counts(self):
        width, size, start, end = 3, 24, 1, 11
        a, b, value = bytes(range(53)), bytes(range(77)), bytes(range(size))
        code = constant(1, a) + constant(2, b) + constant(0, value)
        code += chain(0, 0, byte(start), end, hash_widths(width, size), 1, 2)
        for j in range(start, end):
            value = sha256(a + b + j.to_bytes(width, "big") + value).digest()[:size]
        result = run_program(code + verify_equal(0, value))
        self.assertEqual((result.hash_calls, result.hash_compression_blocks), (10, 30))

        def zero_rounds(count):
            return chain(0, byte(0), byte(0), 0, hash_widths(1, 1), *([zeros(0)] * count))
        run_program(zero_rounds(62) + verify_equal(0, b"\x00"))
        with self.assertRaises(ScriptFailure):
            run_program(zero_rounds(63))

        for length in (502, 503):
            # Includes a one-byte counter and one-byte state for a maximum 1024-byte message.
            prefix = constant(1, bytes(520)) + constant(2, bytes(length))
            zero = chain(0, byte(0), byte(0), 0, hash_widths(1, 1), 1, 2)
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
                code = constant(0, prefix) + constant(1, index.to_bytes(8, "big"))
                code += path(0, 0, 1, depth | (128 if hash_leaf else 0),
                          hash_widths(width, size), NEXT_ITEM)
                run_program(code + verify_equal(0, root), node + b"".join(siblings))

    def test_maximum_size_default_bank_reuse(self):
        value = bytes(range(256)) * 2 + bytes(8)
        # Wrap the full bank once, checking each reused 520-byte slot.
        code = constant(0, value)
        code += static_repeat(4, static_repeat(250, bank_op(BankOp.PUSH, 0, 0)))
        shift = bank_op(BankOp.POPFRONT, 0, 1) + bank_op(BankOp.PUSH, 0, 1)
        code += static_repeat(4, static_repeat(250, shift))
        pop = bank_op(BankOp.POP, 0, 1) + verify_equal(0, 1)
        code += static_repeat(4, static_repeat(250, pop))
        run_program(code, annex=b"\x50" + bytes(400_000))
