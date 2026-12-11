"""Wire vectors for the independently specified 4h reconstruction."""

import unittest

from .wire import MAX_OUTPUT, Reject, decode, encode_tokens


class WireTest(unittest.TestCase):
    # Hand-built stream. Symbols 0 and 1 of the header alphabet have width 1.
    # Its 333 individual code lengths are all zero except for literal A,
    # end-of-block, and the first (unused) distance. The body bits are 0, 1.
    SINGLE_A = bytes.fromhex(
        "01 00 00 00 0e 20 00 00 00 00 80 00 00 00 00 00 "
        "00 00 00 08 00 00 00 00 00 00 00 00 00 00 00 00 "
        "00 00 00 00 00 00 00 00 00 00 00 04 00 00 00 01 "
        "00 00 00 00 00 01"
    )

    def test_hand_encoded_literal(self):
        self.assertEqual(decode(self.SINGLE_A), b"A")

    def test_exact_consumption(self):
        data = self.SINGLE_A
        for invalid in (data[:-1], data + b"\x00", data[:-1] + b"\x81",
                        b"\x00" + data[1:], b"\x02" + data[1:],
                        (MAX_OUTPUT + 1).to_bytes(4, "little") + data[4:]):
            with self.subTest(invalid=invalid.hex()), self.assertRaises(Reject):
                decode(invalid)

    def test_history_and_length_slots(self):
        tokens = list(b"abcd") + [(3, 4), (7, 3), (9, 2), (11, 4), (67, 2)]
        tokens += [(258, 1)] * 127
        tokens += [(227, 32769), (257, 32770), (258, 32769)]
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

    def test_encoder_validates_parse(self):
        for size, tokens in ((0, [65]), (3, [(3, 1)]), (4, [65, (3, 0)]),
                             (2, [65, (1, 1)]), (1, [256])):
            with self.subTest(tokens=tokens), self.assertRaises(ValueError):
                encode_tokens(size, tokens)


if __name__ == "__main__":
    unittest.main()
