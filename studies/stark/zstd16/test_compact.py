"""Check that removing framing preserves the exact stock Zstd blocks."""

from compression.zstd import CompressionParameter, compress, decompress
import unittest

from inline_repeat import compact_size
from page_schedule import schedule_size
from studies.stark.zstd16.compact import pack, restore


def stock(program):
    return compress(program, options={CompressionParameter.compression_level: 20,
                                      CompressionParameter.window_log: 14})


class CompactTest(unittest.TestCase):
    def test_round_trip(self):
        # Bitcoin CompactSize and Zstd's biased size field change width
        # at different lengths. Only D controls the block and tape layout.
        for size in (252, 253, 255, 256, 16384, 16385, 65535, 65536, 65791, 65792, 131072, 131073):
            with self.subTest(size=size):
                program = b"a" * size
                frame = stock(program)
                tape = bytes(schedule_size(size))
                body = pack(frame, size, tape)
                start = 5 + int(size > 16384) + (1 << (frame[4] >> 6))
                if size <= 16384:
                    start += 3
                self.assertEqual(body, compact_size(size) + tape + frame[start:])
                self.assertEqual(restore(body), frame)
                self.assertEqual(decompress(restore(body)), program)

    def test_raw_fallback(self):
        for program in (b"", bytes(range(128))):
            self.assertIsNone(pack(stock(program), len(program)))

    def test_wrong_framing(self):
        frame = stock(b"a" * 256)
        with self.assertRaises(ValueError):
            pack(frame, 257)
        with self.assertRaises(ValueError):
            pack(frame, 256, b"\x00")
        for body in (b"\xfd\x10\x00a", b"\x04", b"\x01ab", compact_size(131073) + b"\x40a"):
            with self.subTest(body=body), self.assertRaises(ValueError):
                restore(body)


if __name__ == "__main__":
    unittest.main()
