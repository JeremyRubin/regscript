"""Conformance vectors for the published stage 4h wire format."""

import unittest

from .wire import MAX_OUTPUT, Reject, decode, encode_tokens, huffman_widths


class WireTest(unittest.TestCase):
    EXAMPLE = bytes.fromhex("290080630100000000618cc974e68f18d606630f")

    def test_published_example(self):
        expected = bytes.fromhex("767e") * 20 + b"\x51"
        self.assertEqual(decode(self.EXAMPLE), expected)
        self.assertEqual(encode_tokens(41, [0x76, 0x7e, (38, 2), 0x51]), self.EXAMPLE)

    def test_explicit_duplicate_distance(self):
        # X, Y, new(3, 1), X, Y, rep3(3). Inserting 1 explicitly changes
        # [1, 2, 3] to [1, 1, 2], so the third slot copies from two back.
        data = bytes.fromhex("0a0080030100000000419aef2f32f0300583c101")
        self.assertEqual(decode(data), b"XYYYYXYXYX")

    def test_rejection_order(self):
        data = self.EXAMPLE
        invalid = (
            (data[:2], "truncated"),
            (data[:-1], "truncated"),
            ((MAX_OUTPUT + 1).to_bytes(3, "little"), "output-limit"),
            (bytes(8), "incomplete-code"),
            (bytes([39]) + data[1:], "overrun"),
            (data + b"\x00", "trailing"),
            (data[:-1] + b"\x8f\x00", "padding"),
        )
        for stream, reason in invalid:
            with self.subTest(reason=reason), self.assertRaises(Reject) as error:
                decode(stream)
            self.assertEqual(str(error.exception), reason)

    def test_history_and_length_slots(self):
        tokens = list(b"abcd") + [(3, 4), (7, 3), (9, 2), (11, 4), (67, 2)]
        tokens += [(258, 1), (259, 1), (514, 2), (515, 3), (65538, 4)]
        tokens += [(227, 32769), (257, 65536), (258, 65537)]
        expected = bytearray()
        for token in tokens:
            if isinstance(token, int):
                expected.append(token)
            else:
                length, distance = token
                for _ in range(length):
                    expected.append(expected[-distance])
        self.assertEqual(decode(encode_tokens(len(expected), tokens)), expected)

    def test_empty_and_literal_only(self):
        for data in (b"", b"x", bytes(range(256))):
            self.assertEqual(decode(encode_tokens(len(data), data)), data)

    def test_bounded_huffman(self):
        self.assertEqual(huffman_widths([1, 1, 2, 3, 5, 8], 3), [3, 3, 3, 3, 2, 2])

    def test_encoder_validates_parse(self):
        for size, tokens in ((0, [65]), (3, [(3, 1)]), (4, [65, (3, 0)]),
                             (2, [65, (1, 1)]), (1, [256])):
            with self.subTest(tokens=tokens), self.assertRaises(ValueError):
                encode_tokens(size, tokens)


if __name__ == "__main__":
    unittest.main()
