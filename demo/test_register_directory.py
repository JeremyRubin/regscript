"""Canonical directory encodings for the packed RegScript leaf."""

import unittest

from register_deque import CURSOR_UNIT, Routine, directory_header, deque_program, read_directory, read_directory_header, uint
from register_vm import _Reader
from script_vm import ScriptFailure


def decode(raw):
    reader = _Reader(raw, 0, len(raw))
    result = read_directory_header(reader)
    if reader.pos != len(raw):
        raise AssertionError("unconsumed header bytes")
    return result


class DirectoryTests(unittest.TestCase):
    def test_all_counts(self):
        for regions in range(65):
            for routines in range(256):
                raw = directory_header(regions, routines)
                self.assertEqual(decode(raw), (regions, routines, None))
                if len(raw) == 1:
                    with self.assertRaises(ScriptFailure):
                        decode(bytes([63 + regions, routines]))

    def test_header_boundaries(self):
        for hex_bytes, counts in [
            ("00", (0, 0, None)),
            ("3e", (6, 7, None)),
            ("46 07", (7, 7, None)),
            ("3f 08", (0, 8, None)),
            ("80 00", (0, 0, 0)),
            ("89 80 01", (1, 1, 128)),
            ("ff 80 92 f4 01 ff", (64, 255, 4_000_000)),
        ]:
            raw = bytes.fromhex(hex_bytes)
            self.assertEqual(decode(raw), counts)
            self.assertEqual(directory_header(*counts), raw)

    def test_invalid_header(self):
        for raw in (b"", b"\x3f", b"\xff\0", b"\x80\x80\0", b"\x80" + uint(4_000_001)):
            with self.assertRaises(ScriptFailure):
                decode(raw)
        for args in ((65, 0), (0, 256), (0, 0, 4_000_001)):
            with self.assertRaises(ValueError):
                directory_header(*args)

    def test_default_layout(self):
        raw = deque_program([], b"")
        self.assertEqual(raw, bytes.fromhex("00"))
        directory = read_directory(_Reader(raw, 0, len(raw)))
        self.assertEqual(directory.cursor_banks, b"")
        bank, = directory.allocate()
        for _ in range(1000):
            bank.push(bytes(520))
        with self.assertRaises(ScriptFailure):
            bank.push(b"")

    def test_cursor_boundary(self):
        main = bytes.fromhex("5d 00 01 00 ff")
        raw = deque_program([(2049 + 255 * CURSOR_UNIT, 520000)], main, routines=[Routine(bytes.fromhex("52 11"), 1)])
        self.assertEqual(raw, bytes.fromhex("09 81 f0 3f c0 de 1f 21 52 11") + main)
        directory = read_directory(_Reader(raw, 0, len(raw)))
        self.assertEqual(directory.cursor_banks, bytes(255))
        self.assertEqual(directory.allocate()[0].peek(519999), bytes(1))
        self.assertEqual(raw[directory.main_start:], main)

    def test_cursor_limits_precede_success(self):
        for regions in ([(1 + CURSOR_UNIT, 520001)], [(1 + 256 * CURSOR_UNIT, 1)],
                        [(1 + 255 * CURSOR_UNIT, 1), (1 + CURSOR_UNIT, 1)]):
            with self.assertRaises(ValueError):
                deque_program(regions, b"\xf0")
            raw = bytes([len(regions)]) + b"".join(uint(w) + uint(c) for w, c in regions) + b"\xf0"
            with self.assertRaises(ScriptFailure):
                read_directory(_Reader(raw, 0, len(raw)))

    def test_routine_signatures(self):
        for k in range(16):
            for results in ((), (0,), (0, 2), (14,), tuple(range(15))):
                entry = Routine(b"\x52\x11", k, results)
                raw = deque_program([], b"", routines=[entry])
                d = read_directory(_Reader(raw, 0, len(raw)))
                self.assertEqual(d.arities, bytes([k]))
                self.assertEqual(d.returns, (sum(1 << i for i in results),))
        for results in ((1, 1), (3, 2), (-1,), (15,)):
            with self.assertRaises(ValueError):
                Routine(b"", returns=results).descriptor()
        for bad in ("2f", "2f f0", "2f f0 ff", "2f f1 00 00 52 11",
                    "2f ff ff 3f 52 11", "2f f0 00 80 52 11", "2f 00 52 11"):
            raw = b"\x08" + bytes.fromhex(bad)
            with self.assertRaises(ScriptFailure):
                read_directory(_Reader(raw, 0, len(raw)))

    def test_shared_ranges(self):
        raw = deque_program([], b"\x5c\x07", routines=[Routine(b"\x52\x11")] + [Routine(b"")] * 7)
        self.assertEqual(raw, bytes.fromhex("3f 08 20 00 00 00 00 00 00 00 52 11 5c 07"))
        directory = read_directory(_Reader(raw, 0, len(raw)))
        self.assertEqual(directory.routines, ((10, 12),) * 8)
        self.assertEqual(directory.main_start, 12)

    def test_bad_directory_precedes_success(self):
        for hex_bytes in ("10 10 10 f0", "08 00 f0", "01 90 08 e8 07 f0",
                          "01 00 01 f0", "01 01 00 f0", "01 91 08 01 f0"):
            raw = bytes.fromhex(hex_bytes)
            with self.assertRaises(ScriptFailure):
                read_directory(_Reader(raw, 0, len(raw)))
