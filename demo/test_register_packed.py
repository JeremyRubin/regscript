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


def run_packed(code, payload=b"", budget=680):
    from fips205_spend import make_p2mr_transaction
    from register_vm import DEQUE_LEAF_VERSION, PackedMachine

    tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
    leaf = tx.context.authenticate_leaf(code, tx.control_block)
    vm = PackedMachine([payload], tx.context, leaf, None, budget, research=False)
    vm.execute(code)
    return vm


class PackedExecutionTests(unittest.TestCase):
    def test_examples(self):
        for code, result in examples():
            with self.subTest(program=code.hex()):
                budget = 4096 if code.startswith(bytes.fromhex("80 80 08")) else 680
                if result.startswith(("Fail", "Reject")):
                    with self.assertRaises(ScriptFailure):
                        run_packed(code, budget=budget)
                else:
                    vm = run_packed(code, budget=budget)
                    if result.startswith("Succeed at") or "false arm contains" in result:
                        self.assertEqual(vm.dispatched, 0)

    def test_program_size_transition(self):
        from inline_repeat import compact_size
        for n in range(239, 244):
            code = bytes.fromhex("08 03 b0 0b 0f 22") + bytes([n]) + bytes(n) + bytes.fromhex("5c 00 b1 2c 00")
            self.assertEqual(run_packed(code).registers[1], compact_size(n + 12))

    def test_wide_program_slice(self):
        body = bytes(range(256)) * 2 + bytes(8)
        code = bytes.fromhex("00 20 fd 08 02") + body + bytes.fromhex("50 01 06 b1 17 00 00 15 04")
        self.assertEqual(run_packed(code).registers[1], body[260:])

    def test_reduction_limits(self):
        for mode, maximum in enumerate((132600, 520, 33813000, 255, 33813000, 4160)):
            data = bytes([255 if mode == 4 else 0]) * 520
            code = bytes.fromhex("00 20 fd 08 02") + data + bytes([0xa1, 0, 255, 8 * mode + 3])
            self.assertEqual(run_packed(code).registers[1], maximum.to_bytes(4, "big"))

    def test_inline_price(self):
        code = bytes.fromhex("00 2f 01 11 a0 40 40 00")
        self.assertEqual(run_packed(code, budget=4).budget, 0)
        with self.assertRaises(ScriptFailure):
            run_packed(code, budget=3)
