"""Full Finney-384 transaction, signature binding, and budget regressions."""

import json
import unittest

from finney384 import WIDTH
from finney_register import PublicTables, program
from finney_spend import VECTOR, _receipt, _signed
from register_vm import execute_register
from script_vm import ScriptFailure


class FinneySpendTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads(VECTOR.read_text())
        cls.tables = PublicTables(bytes.fromhex(cls.record["public_key"]), cls.record["window_bits"])
        cls.code = program(cls.tables)
        length = cls.record["annex_bytes"]
        annex = b"\x50" + bytes(length - 1) if length else None
        cls.tx, cls.digest, cls.signature, cls.stream_items = _signed(
            cls.tables, cls.code, annex, bytes.fromhex(cls.record["signature"]),
        )

    def test_recorded_spend(self):
        self.assertEqual(_receipt(self.tables, self.code, self.tx, self.digest,
                                  self.signature, self.stream_items), self.record)

    def test_rejects_changed_signature_and_table_opening(self):
        # The first scalar window follows the signature, offset index, two
        # offset points, and their depth-eight opening. Its proof starts after
        # its own affine point. Edit the bytes the interpreter reads.
        first_window = 2 * WIDTH + 1 + 4 * WIDTH + 8 * 32
        for name, position in (("low bit of s", 2 * WIDTH - 1),
                               ("first window sibling", first_window + 2 * WIDTH)):
            with self.subTest(name=name):
                changed = bytearray(self.stream_items[0])
                changed[position] ^= 1
                with self.assertRaisesRegex(ScriptFailure, "register equality failed"):
                    execute_register(self.code, (bytes(changed),), self.tx.control_block,
                                     sighash_context=self.tx.context, annex=self.tx.context.annex)

    def test_annex_binds_the_signature(self):
        annex = b"\x50\x01"
        tx, digest, _, stream_items = _signed(self.tables, self.code, annex)
        self.assertNotEqual(digest, self.digest)
        execute_register(self.code, stream_items, tx.control_block,
                         sighash_context=tx.context, annex=annex)
        with self.assertRaises(ScriptFailure):
            execute_register(self.code, self.stream_items, tx.control_block,
                             sighash_context=tx.context, annex=annex)
