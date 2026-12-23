"""Canonical directory encodings for the packed RegScript leaf."""

import unittest

from register_deque import directory_header, read_directory_header, uint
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
