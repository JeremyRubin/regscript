"""Bit-order and bounds vectors for the proposed packed-bit decoder."""

import unittest

from script_vm import (
    CostSchedule, ScriptFailure, decode_script_num, encode_script,
    encode_script_num, execute,
)


CONTROL = bytes([0xC2]) + bytes(32)


def run_unpack(data, offset, width, count, order, *, initial=(), annex=None,
               **kwargs):
    script = encode_script([offset, width, count, order, "UNPACK"])
    stack = [*initial, data]
    return execute(
        script, stack,
        witness_items=[*stack, script, CONTROL]
        + ([annex] if annex is not None else []),
        require_cleanstack=False, **kwargs,
    )


class UnpackTests(unittest.TestCase):
    def test_msb_first_fors_and_wots_symbols(self):
        # FIPS 205 base_2b reads most-significant bits first, including
        # 12-bit FORS indices that cross byte boundaries.
        result = run_unpack(bytes.fromhex("123456"), 0, 12, 2, 0)
        self.assertEqual(tuple(map(decode_script_num, result.stack)),
                         (0x123, 0x456))
        self.assertEqual(result.budget_spent, 2 + 3)
        self.assertEqual(result.hash_calls, 0)

        wots = run_unpack(bytes.fromhex("1abc"), 0, 4, 4, 0)
        self.assertEqual(tuple(map(decode_script_num, wots.stack)),
                         (1, 10, 11, 12))
        self.assertEqual(
            tuple(map(decode_script_num,
                      run_unpack(bytes.fromhex("ca31"), 3, 5, 2, 0).stack)),
            (10, 6),
        )

    def test_lsb_first_bit_order(self):
        data = bytes(range(32))
        for width, count in ((1, 256), (2, 128), (4, 64), (8, 32)):
            with self.subTest(width=width):
                result = run_unpack(data, 0, width, count, 1,
                                    annex=b"\x50" + bytes(300))
                expected = tuple(
                    (data[(i * width) // 8] >> ((i * width) % 8))
                    & ((1 << width) - 1)
                    for i in range(count)
                )
                self.assertEqual(tuple(map(decode_script_num, result.stack)),
                                 expected)
        self.assertEqual(
            tuple(map(decode_script_num,
                      run_unpack(bytes.fromhex("123456"), 0, 12, 2, 1).stack)),
            (0x412, 0x563),
        )
        self.assertEqual(
            run_unpack(bytes.fromhex("80ff"), 0, 8, 2, 1).stack,
            (encode_script_num(128), encode_script_num(255)),
        )

    def test_fips_h_msg_tree_and_leaf_offsets(self):
        digest = bytes(range(30))
        # SHA2-128s H_msg gives 21 FORS bytes, then seven tree bytes and
        # two leaf bytes. The top 2 and 7 bits of the latter fields are
        # ignored, respectively.
        fors = run_unpack(digest, 0, 12, 14, 0)
        expected_fors = tuple(
            (int.from_bytes(digest[:21], "big") >> (168 - 12 * (i + 1)))
            & 0xFFF
            for i in range(14)
        )
        self.assertEqual(tuple(map(decode_script_num, fors.stack)),
                         expected_fors)
        tree = run_unpack(digest, 21 * 8 + 2, 9, 6, 0)
        tree_value = int.from_bytes(digest[21:28], "big") & ((1 << 54) - 1)
        self.assertEqual(tuple(map(decode_script_num, tree.stack)),
                         tuple((tree_value >> (9 * (5 - i))) & 0x1FF
                               for i in range(6)))
        leaf = run_unpack(digest, 28 * 8 + 7, 9, 1, 0)
        self.assertEqual(decode_script_num(leaf.stack[0]),
                         int.from_bytes(digest[28:30], "big") & 0x1FF)

    def test_invalid_operands_and_bit_range(self):
        cases = [
            (b"\xff", -1, 1, 1, 0, "offset out of range"),
            (b"\xff", 9, 1, 1, 0, "offset out of range"),
            (b"\xff", 0, 0, 1, 0, "width or count out of range"),
            (b"\xff", 0, 17, 1, 0, "width or count out of range"),
            (b"\xff", 0, 1, 0, 0, "width or count out of range"),
            (b"\xff", 0, 1, 257, 0, "width or count out of range"),
            (b"\xff", 0, 1, 1, 2, "order out of range"),
            (b"\xff", 7, 2, 1, 0, "bit range exceeds data"),
        ]
        for data, offset, width, count, order, message in cases:
            with self.subTest(offset=offset, width=width, count=count,
                              order=order), self.assertRaisesRegex(
                                  ScriptFailure, message):
                run_unpack(data, offset, width, count, order)

        for bad_number in (b"\x00", b"\x80", b"\x01\x00"):
            with self.subTest(bad_number=bad_number), self.assertRaisesRegex(
                ScriptFailure, "nonminimal|exceeds length limit"
            ):
                run_unpack(b"\xff", bad_number, 1, 1, 0)
        with self.assertRaisesRegex(ScriptFailure, "UNPACK data length"):
            run_unpack(bytes(521), 0, 1, 1, 0,
                       max_stack_element_size=1024)
        script = encode_script(["UNPACK"])
        with self.assertRaisesRegex(ScriptFailure, "stack underflow"):
            execute(script, (), witness_items=[script, CONTROL])

    def test_projected_stack_and_budget_preflight(self):
        self.assertEqual(len(run_unpack(bytes(32), 0, 1, 256, 0,
                                        initial=[b""] * 744).stack), 1000)
        with self.assertRaisesRegex(ScriptFailure, "stack exceeds 1000"):
            run_unpack(bytes(32), 0, 1, 256, 0,
                       initial=[b""] * 745)

        class ExpensiveSchedule(CostSchedule):
            def unpack(self, bit_width: int, count: int) -> int:
                return 1_000_000

        with self.assertRaisesRegex(ScriptFailure, "validation budget exhausted"):
            run_unpack(b"\xff", 0, 1, 1, 0,
                       cost_schedule=ExpensiveSchedule())

    def test_unexecuted_call_does_not_validate_or_debit(self):
        script = encode_script([0, "IF", "UNPACK", "ENDIF", 1])
        result = execute(script, (), witness_items=[script, CONTROL])
        self.assertEqual(result.stack, (b"\x01",))
        self.assertEqual(result.budget_spent, 0)


if __name__ == "__main__":
    unittest.main()
