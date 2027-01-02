"""Exhaust both the scalar inputs and the two-byte ALU field space."""

from itertools import product
import unittest

from register_alu import MODES, decode_alu, encode_alu, reserved_alu


def canonical(mode, tag):
    if mode < 4 or mode >= 8:
        if 32 <= tag < 48:
            return 16
    if mode >= 8 and 16 < tag < 32:
        return 17
    return tag


class GroupedAlu(unittest.TestCase):
    def test_all_pairs(self):
        selectors = (*range(15), *range(16, 49), *range(64, 128))
        used = set()
        for mode, a, b in product(range(10), selectors, selectors):
            dst = (a + b) & 15
            header, x, y = encode_alu(MODES[mode], dst, a, b)
            self.assertEqual(header, 0x80 | dst)
            used.add((x, y))
            op, left, right = decode_alu(x, y)
            self.assertEqual(op, MODES[mode])
            expected = canonical(mode, a), canonical(mode, b)
            if op in (5, 7):  # SUB and LT preserve operand order.
                self.assertEqual((left, right), expected)
            else:
                self.assertEqual(sorted((left, right)), sorted(expected))

        self.assertEqual(len(used), 62664)
        for x, y in product(range(256), repeat=2):
            if (x, y) in used:
                self.assertFalse(reserved_alu(x, y))
                op, a, b = decode_alu(x, y)
                self.assertEqual(encode_alu(op, 0, a, b), bytes((128, x, y)))
            elif reserved_alu(x, y):
                self.assertIsNone(decode_alu(x, y))
            else:
                with self.assertRaisesRegex(ValueError, "boolean literal"):
                    decode_alu(x, y)

    def test_wire_positions(self):
        self.assertEqual(encode_alu(4, 15, 1, 2), bytes.fromhex("8f 01 02"))
        self.assertEqual(encode_alu(5, 0, 48, 0), bytes.fromhex("80 0f 20"))
        self.assertEqual(sum(reserved_alu(x, y) for x, y in product(range(256), repeat=2)),
                         28 * 64)
