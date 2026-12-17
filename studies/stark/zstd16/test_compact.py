"""Check that removing framing preserves the exact stock Zstd blocks."""

from compression.zstd import decompress
import unittest

from inline_repeat import compact_size
from page_schedule import PAGE_BYTES, PagePlan, schedule_size
from compact_zstd import decode, decoded_size, encode, pack, restore, stock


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
                self.assertEqual(bool(frame[4] & 0x20), size <= 131072)
                start = 5 + (1 << (frame[4] >> 6)) + (3 if size <= 131072 else 1)
                self.assertEqual(body, compact_size(size) + tape + frame[start:])
                self.assertEqual(restore(body), frame)
                self.assertEqual(decompress(restore(body)), program)
                self.assertEqual(decoded_size(body), size)
                self.assertEqual(decode(body, size), program)
                self.assertIsNone(decode(body, size + 1))

    def test_exact_match_lifetimes(self):
        program = b"AB" * 65541
        plan = PagePlan(len(program))
        body = encode(program, plan)
        self.assertEqual(decode(body, len(program)), program)
        # Only page 63 supplies match bytes to the final page. Keep it and
        # pages 0..61 for execution, leaving just slot 62 to overwrite.
        self.assertEqual([i for i, last in enumerate(plan.expiry[:64]) if last == 64], [63])
        plan.touch(64 * PAGE_BYTES)
        for page in range(62):
            plan.touch(page * PAGE_BYTES)
        self.assertEqual(encode(program, plan), body[:5] + bytes([62]) + body[6:])
        self.assertIsNone(decode(body[:5] + bytes([63]) + body[6:], len(program)))
        plan.touch(62 * PAGE_BYTES)
        self.assertIsNone(encode(program, plan))

    def test_raw_fallback(self):
        for program in (b"", bytes(range(128))):
            self.assertIsNone(pack(stock(program), len(program)))

    def test_split_resident_frame(self):
        # Even a single-segment frame can contain several blocks.
        size = 131072
        header = stock(b"a" * size)[:9]
        first = ((65536 << 3) | 2).to_bytes(3, "little") + b"a"
        last = ((65536 << 3) | 3).to_bytes(3, "little") + b"b"
        frame = header + first + last
        self.assertEqual(decompress(frame), b"a" * 65536 + b"b" * 65536)
        self.assertIsNone(pack(frame, size))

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
