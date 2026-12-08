"""Consensus boundaries for the experimental field operations and window spend."""

import json
import unittest
from pathlib import Path

from finney384 import P, WIDTH, encoded, public_key
from finney_register import PublicTables
from finney_spend import TEST_SECRET
from register_fips205 import emit
from register_vm import Op, _scan_success, execute_register, policy_const, policy_op
from script_vm import ScriptFailure
from test_register_control import run_program
from witness_stream import pack_stream

import lanes
import signed_windows
import windowed
from run import signed


class ModularTests(unittest.TestCase):
    def test_residue_operations(self):
        for n in (1, 8, 48, 520):
            m = 256**n - 2  # A composite even modulus is valid.
            for op, expected in ((0x21, m - 1), (0x22, 2)):
                with self.subTest(n=n, op=op):
                    code = b"".join(policy_const(i, x.to_bytes(n, "big"))
                                    for i, x in enumerate((m - 2, m - 1, m, expected)))
                    code += policy_op(op, 0, 0, 1, 2) + emit(Op.VERIFY_EQUAL, 0, 3)
                    self.assertFalse(_scan_success(code, 0, len(code)))
                    run_program(code, annex=b"\x50" + bytes(16000))

    def test_invalid_residues(self):
        values = ((b"", b"", b""), (b"\x00", b"\x00", b"\x01"),
                  (b"\x06", b"\x01", b"\x05"), (b"\x01", b"\x05", b"\x05"),
                  (b"\x00\x01", b"\x00\x01", b"\x00\x05"), (b"", b"\x01", b"\x05"))
        for x, y, m in values:
            for op in (0x21, 0x22):
                with self.subTest(x=x, y=y, m=m, op=op), self.assertRaises(ScriptFailure):
                    code = b"".join(policy_const(i, v) for i, v in enumerate((x, y, m)))
                    run_program(code + policy_op(op, 1, 0, 1, 2))

    def test_window_proof_binding(self):
        record = json.loads(Path(__file__).with_name("receipts.json").read_text())["windows8"]
        public = public_key(TEST_SECRET)
        tables = PublicTables(public, 8)
        code = windowed.program(tables)

        def arguments(message, signature):
            return windowed.witness_stream(tables, message, signature)

        tx, _, _, pages = signed(public, code, arguments, record["annex_bytes"],
                                 bytes.fromhex(record["signature"]))
        def verify(pages):
            return execute_register(code, pages, tx.control_block, sighash_context=tx.context,
                                    annex=tx.context.annex)

        self.assertGreater(verify(pages).decoded_positions, 0)
        wire = b"".join(pages)
        first_window = 2 * WIDTH + 1 + 4 * WIDTH + 8 * 32
        for name, offset in (("response", 2 * WIDTH - 1), ("sibling", first_window + 2 * WIDTH),
                             ("slope", first_window + 2 * WIDTH + 8 * 32), ("final slope", -1)):
            with self.subTest(name=name), self.assertRaises(ScriptFailure):
                changed = bytearray(wire)
                changed[offset] ^= 1
                verify(pack_stream(bytes(changed)))


    def test_reconstructed_table_y(self):
        record = json.loads(Path(__file__).with_name("receipts.json").read_text())["signed8"]
        public = public_key(TEST_SECRET)
        tables = signed_windows.PublicTables(public, 8)
        code = signed_windows.program(tables)

        def arguments(message, signature):
            return signed_windows.witness_stream(tables, message, signature)

        tx, _, _, pages = signed(public, code, arguments, record["annex_bytes"],
                                 bytes.fromhex(record["signature"]))
        def verify(wire):
            return execute_register(code, pack_stream(wire), tx.control_block,
                                    sighash_context=tx.context, annex=tx.context.annex)

        wire = b"".join(pages)
        self.assertGreater(verify(wire).decoded_positions, 0)
        start = 2 * WIDTH + 1
        opening = start + 4 * WIDTH + 8 * 32
        x1, y1, x2, slope = (int.from_bytes(wire[i:i + WIDTH], "big")
                             for i in (start, start + WIDTH, opening, opening + WIDTH))
        y2 = (y1 + slope * (x2 - x1)) % P
        # This slope reaches another valid point with exactly the same x.
        opposite = (-y2 - y1) * pow(x2 - x1, -1, P) % P
        for name, pos, replacement in (("opposite y", opening + WIDTH, encoded(opposite)),
                                       ("equal x", opening, encoded(x1)),
                                       ("sibling", opening + 2 * WIDTH, bytes(32))):
            with self.subTest(name=name), self.assertRaises(ScriptFailure):
                verify(wire[:pos] + replacement + wire[pos + len(replacement):])


    def test_interleaved_doubling_is_bound(self):
        record = json.loads(Path(__file__).with_name("receipts.json").read_text())["lanes4"]
        public = public_key(TEST_SECRET)
        tables = lanes.PublicTables(public, 4)
        code = lanes.program(tables)

        def arguments(message, signature):
            return lanes.witness_stream(tables, message, signature)

        tx, _, _, pages = signed(public, code, arguments, record["annex_bytes"],
                                 bytes.fromhex(record["signature"]))
        result = execute_register(code, pages, tx.control_block, sighash_context=tx.context,
                                  annex=tx.context.annex)
        self.assertEqual(result.budget_spent, record["work"])
        first_opening = 2 * WIDTH + 1 + 4 * WIDTH + 8 * 32
        tangent = first_opening + len(tables.roots) * (2 * WIDTH + 15 * 32)
        changed = bytearray(b"".join(pages))
        changed[tangent] ^= 1
        with self.assertRaises(ScriptFailure):
            execute_register(code, pack_stream(bytes(changed)), tx.control_block,
                             sighash_context=tx.context, annex=tx.context.annex)


if __name__ == "__main__":
    unittest.main()
