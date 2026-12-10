import unittest
from unittest.mock import patch

from register_policy import PolicyOp, hash_work, value_op
from script_vm import ScriptFailure, encode_script_num


class RegisterPolicyValuesTest(unittest.TestCase):
    def check(self, op, inputs, expected, units):
        charges = []
        self.assertEqual(value_op(op, inputs, charges.append), expected)
        self.assertEqual(sum(charges), units)

    def test_bytes_and_booleans(self):
        self.check(PolicyOp.EQUAL, (b"", b"\0"), b"", 1)
        self.check(PolicyOp.EQUAL, (bytes(520), bytes(520)), b"\x01", 65)
        self.check(PolicyOp.SIZE, (bytes(520),), encode_script_num(520), 0)
        self.check(PolicyOp.TRUTH, (b"",), b"", 0)
        self.check(PolicyOp.TRUTH, (bytes(9),), b"", 2)
        self.check(PolicyOp.TRUTH, (b"\x80",), b"", 1)
        self.check(PolicyOp.TRUTH, (b"\x80\x00",), b"\x01", 1)
        self.check(PolicyOp.NOT, (b"\0",), b"\x01", 1)
        self.check(PolicyOp.BOOLAND, (b"\x01", b"\x80"), b"", 1)
        self.check(PolicyOp.BOOLOR, (b"", b"\x00\x80"), b"", 1)
        self.check(PolicyOp.BOOLOR, (b"\0", bytes(8) + b"x"), b"\x01", 2)

    def test_numeric_operations(self):
        self.check(PolicyOp.NUMEQUAL, (b"\x80", b""), b"\x01", 0)
        self.check(PolicyOp.LT, (b"\x81", b""), b"\x01", 0)
        self.check(PolicyOp.SUB, (b"\x01\x00", b"\x02"), b"\x81", 0)
        limit = bytes.fromhex("ffffff7f")
        self.check(PolicyOp.ADD, (limit, b"\x01"), bytes.fromhex("0000008000"), 0)

    def test_binary_byte_operations_preserve_width_and_alignment(self):
        # Three plus five bytes costs one unit in either operand order.
        a = bytes.fromhex("80 35 00 81 00")
        b = bytes.fromhex("ff 0f f0")
        for op, result, empty_result in (
            (PolicyOp.XOR, "7f 3a f0 81 00", a),
            (PolicyOp.AND, "80 05 00 00 00", bytes(5)),
            (PolicyOp.OR, "ff 3f f0 81 00", a),
        ):
            with self.subTest(op=op):
                for operands in ((a, b), (b, a)):
                    self.check(op, operands, bytes.fromhex(result), 1)
                self.check(op, (b"", a), empty_result, 1)
                self.check(op, (b"", b""), b"", 0)
        full = b"\xff" * 520
        self.check(PolicyOp.XOR, (full, full), bytes(520), 130)

    def test_unary_byte_operations_preserve_width(self):
        value = bytes.fromhex("00 80 a5 ff")
        for op, result in ((PolicyOp.INVERT, "ff 7f 5a 00"), (PolicyOp.BYTEREV, "ff a5 80 00")):
            with self.subTest(op=op):
                self.check(op, (value,), bytes.fromhex(result), 1)
                self.check(op, (b"",), b"", 0)
        self.check(PolicyOp.BYTEREV, (bytes(519) + b"\x01",), b"\x01" + bytes(519), 65)

    def test_signed_word_boundaries(self):
        maximum = bytes.fromhex("ff ff ff ff ff ff ff 7f")
        minimum = bytes.fromhex("00 00 00 00 00 00 00 80 80")
        self.check(PolicyOp.ADD, (maximum, b"\x01"), minimum, 0)
        self.check(PolicyOp.SUB, (minimum, b"\x01"), maximum, 0)
        self.check(PolicyOp.ADD, (minimum, minimum), b"", 0)
        self.check(PolicyOp.LT, (minimum, maximum), b"\x01", 0)
        self.check(PolicyOp.LT, (maximum, minimum), b"", 0)
        self.check(PolicyOp.NUMEQUAL, (maximum, maximum + b"\x00"), b"\x01", 0)
        self.check(PolicyOp.ADD, (bytes(8) + b"\x80", bytes(9)), b"", 0)

    def test_numeric_input_out_of_range(self):
        for value in (encode_script_num(1 << 63), encode_script_num(-(1 << 63) - 1), bytes(10)):
            for op in (PolicyOp.ADD, PolicyOp.SUB, PolicyOp.NUMEQUAL, PolicyOp.LT):
                with self.subTest(op=op, value=value.hex()), self.assertRaises(ScriptFailure):
                    value_op(op, (b"", value), lambda n: None)

    def test_hashes_and_funding(self):
        for op, expected, calls in (
            (PolicyOp.SHA1, "a9993e364706816aba3e25717850c26c9cd0d89d", 1),
            (PolicyOp.RIPEMD160, "8eb208f7e05d987a9b044a8e98c6b087f15a0bfc", 1),
            (PolicyOp.HASH160, "bb1be98c142444d7a56aa3981c3942a978e4dc33", 2),
            (PolicyOp.HASH256, "4f8b42c22dd3729b519ba6f68d2da7cc5b2d606d05daed5ad5128cc03e6c6358", 2),
        ):
            with self.subTest(op=op):
                premium = op in (PolicyOp.RIPEMD160, PolicyOp.HASH160)
                self.check(op, (b"abc",), bytes.fromhex(expected), 2 * calls + premium)
                self.assertEqual(hash_work(op, 55), (calls, calls))
                self.assertEqual(hash_work(op, 56), (calls, calls + 1))
                self.assertEqual(hash_work(op, 520), (calls, calls + 8))

        def unfunded(units):
            self.assertEqual(units, 12)
            raise ScriptFailure("insufficient work")

        with patch("register_policy.sha256") as hasher:
            with self.assertRaises(ScriptFailure):
                value_op(PolicyOp.HASH256, (bytes(520),), unfunded)
            hasher.assert_not_called()

    def test_operand_count(self):
        for op, inputs in ((PolicyOp.ARG, ()), (PolicyOp.ADD, (b"",)),
                           (PolicyOp.SIZE, (b"", b""))):
            with self.subTest(op=op), self.assertRaises(ScriptFailure):
                value_op(op, inputs, lambda n: None)
