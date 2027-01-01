"""Finite-domain checks for the grouped and variable-width ALU formats."""

from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from alu import INDEX, NAMES, TABLE, direct, grouped, ungroup, unpack_direct
from bench_alu import build, exhaustive, measure
from packing import OPS, SCALARS, canonical
from study import projected, sites
from register_alu import encode_alu
from register_policy import PolicyOp


class AluTests(unittest.TestCase):
    def test_native_fields(self):
        with TemporaryDirectory() as tmp:
            measure(build(Path(tmp)), exhaustive(), check_only=True)

    def test_selector_space(self):
        self.assertCountEqual(NAMES, OPS)
        used = set()
        for op, a, b in product(OPS, SCALARS, SCALARS):
            dst = (a + b) % 16
            code = grouped(op, dst, a, b)
            self.assertEqual(code, encode_alu(PolicyOp[op], dst, a, b))
            header, x, y = code
            self.assertEqual(header, 0x80 + dst)
            used.add((x, y))
            name, left, right = ungroup(x, y)
            self.assertEqual(name, op)
            expected = (canonical(op, a), canonical(op, b))
            if op in ("SUB", "LT"):
                self.assertEqual((left, right), expected)
            else:
                self.assertEqual(sorted((left, right)), sorted(expected))

            wide = direct(op, dst, a, b)
            self.assertEqual(wide[0], header)
            self.assertEqual(len(wide), 4 if max(a, b) >= 64 else 3)
            self.assertEqual(unpack_direct(wide[1:]), (op, a, b))

        self.assertEqual(len(used), 62664)
        self.assertEqual(len(INDEX), 996)
        self.assertEqual(TABLE[996:], [None] * 28)
        for x, y in product(range(256), repeat=2):
            decoded = ungroup(x, y)
            if (x, y) not in used:
                self.assertIsNone(decoded)
            else:
                name, a, b = decoded
                self.assertEqual(grouped(name, 0, a, b), bytes((0x80, x, y)))

    def test_direct_boundaries(self):
        self.assertIsNone(unpack_direct(b"\x80\x80"))
        self.assertIsNone(unpack_direct(b"\xca\x40\x00"))
        self.assertIsNone(unpack_direct(b"\xca\x00\x00"))
        with self.assertRaisesRegex(ValueError, "unnecessary"):
            unpack_direct(b"\xc0\x00\x01")
        with self.assertRaisesRegex(ValueError, "invalid scalar"):
            unpack_direct(b"\x00\x0f")

    def test_loop_with_memory_and_ordinal(self):
        # SUB r3 m0[0] i followed by ADD push(m0) r1 r2.
        code = bytes.fromhex("01 08 02 50 00 06 83 28 af 8f 01 02")
        maps = list(sites([code]))
        short, = projected([code], maps, encode=grouped)
        mixed, = projected([code], maps, encode=direct)
        self.assertEqual(short, code)
        self.assertEqual(short[:7], bytes.fromhex("01 08 02 50 00 06 83"))
        self.assertEqual(ungroup(*short[7:9]), ("SUB", 0x40, 0x30))
        self.assertEqual(short[9:], bytes.fromhex("8f 01 02"))
        self.assertEqual(mixed, bytes.fromhex("01 08 02 50 00 07 83 c1 40 30 8f 01 02"))
