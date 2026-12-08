"""Consensus-boundary checks for the Compressed Tapleaf byte codec."""

import unittest

from inline_repeat import Counter, Literal, Repeat, encode, expand, preflight, validate
from script_vm import encode_script


class InlineRepeatTests(unittest.TestCase):
    def test_repeat_counts_through_256_use_minimal_compact_size(self) -> None:
        encodings = {
            252: "c0fc0161",
            253: "c0fdfd000161",
            255: "c0fdff000161",
            256: "c0fd00010161",
        }
        for count, hex_encoding in encodings.items():
            with self.subTest(count=count):
                encoded = encode((Repeat(count, (Literal(b"\x61"),)),))
                self.assertEqual(encoded.hex(), hex_encoding)
                self.assertEqual(validate(encoded, count),
                                 (b"\x61" * count, count))
        with self.assertRaisesRegex(ValueError, "count out of range"):
            encode((Repeat(257, (Literal(b"\x61"),)),))
        with self.assertRaisesRegex(ValueError, "count out of range"):
            preflight(bytes.fromhex("c0fd01010161"), 300)
        with self.assertRaisesRegex(ValueError, "nonminimal CompactSize"):
            preflight(bytes.fromhex("c0fdfc000161"), 300)

    def test_256_iteration_counter_reaches_255(self) -> None:
        encoded = encode((Repeat(256, (Counter(),)),))
        expected = encode_script(tuple(range(256)))
        self.assertEqual(len(expected), 623)
        with self.assertRaisesRegex(ValueError, "expansion budget"):
            preflight(encoded, 614)
        self.assertEqual(preflight(encoded, 615), 623)
        self.assertEqual(expand(encoded, 615), expected)
        self.assertEqual(expected[-3:], b"\x02\xff\x00")

        nested = encode((Repeat(256, (Repeat(2, (Counter(1),)),)),))
        parent_indices = encode_script(tuple(
            outer for outer in range(256) for _ in range(2)
        ))
        self.assertEqual(preflight(nested, 1246), 1246)
        self.assertEqual(expand(nested, 1246), parent_indices)

    def test_counter_push_sizes_and_budget_boundaries(self) -> None:
        encoded = encode((Repeat(129, (Counter(),)),))
        expected = encode_script(tuple(range(129)))
        self.assertEqual(len(expected), 242)
        with self.assertRaisesRegex(ValueError, "expansion budget"):
            preflight(encoded, 235)
        self.assertEqual(preflight(encoded, 236), len(expected))
        self.assertEqual(validate(encoded, 236), (expected, 129))

    def test_nested_counter_selects_current_or_enclosing_repeat(self) -> None:
        encoded = encode((Repeat(2, (Repeat(3, (
            Counter(1), Counter(0),
        )),)),))
        expected = encode_script(tuple(
            value for outer in range(2) for inner in range(3)
            for value in (outer, inner)
        ))
        self.assertEqual(validate(encoded, 30), (expected, 12))

        boundary = encode((Repeat(129, (Repeat(2, (Counter(1),)),)),))
        repeated_outer = encode_script(tuple(
            outer for outer in range(129) for _ in range(2)
        ))
        self.assertEqual(preflight(boundary, 500), 484)
        self.assertEqual(expand(boundary, 500), repeated_outer)

    def test_counter_requires_an_active_selected_repeat(self) -> None:
        with self.assertRaisesRegex(ValueError, "counter depth"):
            encode((Counter(),))
        with self.assertRaisesRegex(ValueError, "counter depth"):
            encode((Repeat(2, (Counter(1),)),))
        for malformed in (
            b"\xc0\x01",                  # missing depth
            b"\xc0\x01\x00",              # outside a repeat
            b"\xc0\x02\x03\xc0\x01\x01",  # parent index at top level
        ):
            with self.subTest(malformed=malformed), self.assertRaises(ValueError):
                preflight(malformed, 100)

    def test_repetition_can_complete_a_script_push(self) -> None:
        # The repeat body is one byte, not a complete Script instruction.
        encoded = encode((Literal(b"\x03"), Repeat(3, (Literal(b"A"),))))
        self.assertEqual(encoded, b"\x03\xc0\x03\x01A")
        self.assertEqual(validate(encoded, 20), (b"\x03AAA", 1))

    def test_literal_marker_escape_in_opcode_and_push_data(self) -> None:
        raw = b"\x02\xc0z\xc0"  # push C0,z; then an OP_SUCCESSx byte
        encoded = encode((Literal(raw),))
        self.assertEqual(encoded, b"\x02\xc0\x00z\xc0\x00")
        self.assertEqual(validate(encoded, 20), (raw, 2))
        # BIP 342 stops at an earlier OP_SUCCESSx before parsing a bad push.
        self.assertEqual(validate(b"\x50\x4c\x03a", 20),
                         (b"\x50\x4c\x03a", 1))

    def test_nested_repetition_and_invalid_encoding(self) -> None:
        encoded = encode((Repeat(3, (Repeat(2, (Literal(b"\x61"),)),)),))
        self.assertEqual(expand(encoded, 20), b"\x61" * 6)
        for malformed in (
            b"\xc0",             # truncated escape or repeat count
            b"\xc0\x01",         # truncated counter depth
            b"\xc0\x03\x00",     # empty body
            b"\xc0\xfd\x02\x00\x01x",  # nonminimal count
        ):
            with self.subTest(malformed=malformed), self.assertRaises(ValueError):
                preflight(malformed, 100)
        expensive = encode((Repeat(20, (Literal(b"\x61" * 20),)),))
        with self.assertRaisesRegex(ValueError, "expansion budget"):
            preflight(expensive, len(expensive))


if __name__ == "__main__":
    unittest.main()
