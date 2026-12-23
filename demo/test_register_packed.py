"""Conformance checks for the current RegScript BIP byte layouts."""

from pathlib import Path
import re
import unittest

from register_deque import encode_program
from register_vm import scan_program
from script_vm import ScriptFailure


def examples():
    text = (Path(__file__).resolve().parents[1] / "register-script.md").read_text()
    current = text.split("### Scan vectors for the revised encoding", 1)[1]
    current = current.split("### Reference interpreter", 1)[0]
    for index, section in enumerate(current.split("### ")):
        for raw, result in re.findall(r"^\| `([0-9a-f ]+)` \| (.*?) \|$", section, re.M):
            code = bytes.fromhex(raw)
            yield code if index else bytes(1) + code, result


class PackedScanTests(unittest.TestCase):
    def test_bip_examples(self):
        rows = list(examples())
        self.assertEqual(len(rows), 83)
        for code, result in rows:
            with self.subTest(program=code.hex()):
                if result.startswith(("Reject", "Fail during the scan", "Fail at")):
                    with self.assertRaises(ScriptFailure):
                        scan_program(code)
                else:
                    _, _, marker = scan_program(code)
                    self.assertEqual(marker, result.startswith(("Succeed at", "Succeed. The false arm")))

    def test_every_secondary_header(self):
        reserved = {3, *range(13, 21), *range(24, 36), *range(47, 64),
                    *range(167, 176), *range(192, 256)}
        self.assertEqual(len(reserved), 111)
        for op in range(256):
            with self.subTest(op=op):
                code = bytes([0, 0xb0, op])
                if op in reserved:
                    self.assertTrue(scan_program(code)[2])
                elif op in (1, 42, 43) or 0x50 <= op <= 0x9f:
                    self.assertFalse(scan_program(code)[2])
                else:
                    with self.assertRaises(ScriptFailure):
                        scan_program(code)

    def test_batch_high_ids(self):
        main = bytes([0x5d, 0, 1]) + bytes(255) + bytes([0, 254])
        code = encode_program([], main, routines=[b"\x52\x11"] + [b""] * 254)
        self.assertFalse(scan_program(code)[2])
        with self.assertRaises(ScriptFailure):
            scan_program(code[:-1] + b"\xff")

    def test_depth_and_alias(self):
        body = b"\x52\x11"
        for _ in range(32):
            body = bytes([0x53, 0x11, len(body), 0]) + body
        _, routines, marker = scan_program(encode_program([], b"", routines=[body, b""]))
        self.assertFalse(marker)
        self.assertEqual([r.if_depth for r in routines], [32, 32])
        with self.assertRaises(ScriptFailure):
            scan_program(encode_program([], bytes([0x53, 0x11, len(body), 0]) + body))
