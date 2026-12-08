import unittest

from witness_stream import WitnessStream, pack_pages, pack_stream, read_cost


class WitnessStreamTests(unittest.TestCase):
    def test_read_forward_and_require_eof(self):
        data = bytes(range(240)) * 4
        self.assertEqual(pack_stream(data), (data,))
        cursor = WitnessStream(data)
        self.assertEqual(cursor.read(239), data[:239])
        with self.assertRaisesRegex(ValueError, "unconsumed"):
            cursor.finish()
        self.assertEqual(cursor.read(520), data[239:759])
        self.assertEqual(cursor.read(201), data[759:])
        cursor.finish()
        with self.assertRaisesRegex(ValueError, "exhausted"):
            cursor.read(1)

    def test_cursor_uses_an_immutable_snapshot(self):
        backing = bytearray(b"ab")
        cursor = WitnessStream(backing)
        backing[0] = ord("x")
        value = cursor.read(2)
        self.assertIsInstance(value, bytes)
        self.assertEqual(value, b"ab")

    def test_empty_stream_and_read_bounds(self):
        self.assertEqual(pack_stream(b""), (b"",))
        WitnessStream(b"").finish()
        for width in (0, 521):
            with self.subTest(width=width), self.assertRaises(ValueError):
                WitnessStream(b"x").read(width)
            with self.assertRaises(ValueError):
                read_cost(width)
        self.assertEqual([read_cost(i) for i in (1, 32, 33, 520)], [2, 2, 3, 18])

    def test_historical_page_layout(self):
        self.assertEqual(pack_pages(b""), ())
        WitnessStream.from_pages(()).finish()
        data = bytes(range(241))
        cursor = WitnessStream.from_pages(pack_pages(data))
        self.assertEqual(cursor.read(len(data)), data)
        cursor.finish()
        for pages in ((b"",), (bytes(239), b"x"), (bytes(241),), (bytes(240),) * 1001):
            with self.subTest(count=len(pages)), self.assertRaises(ValueError):
                WitnessStream.from_pages(pages)
