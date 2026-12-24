"""Replay the signed application fixtures on the declared-bank leaf."""

import json
import unittest

from deque_signatures import DIRECTORY, replay
from register_vm import execute_register
from script_vm import ScriptFailure


class DequeSignatureTests(unittest.TestCase):
    def test_signed_spends(self):
        fixtures = sorted(DIRECTORY.glob("*.json"))
        self.assertEqual(len(fixtures), 19)
        for path in fixtures:
            with self.subTest(example=path.stem):
                code, stream, tx, result = replay(json.loads(path.read_text()))
                self.assertGreater(result.hash_calls, 0)
                # An obsolete encoding can scan as SUCCESS before checking the proof.
                for offset in (0, len(stream) // 2, len(stream) - 1):
                    damaged = bytearray(stream)
                    damaged[offset] ^= 1
                    with self.subTest(offset=offset), self.assertRaises(ScriptFailure):
                        execute_register(code, [bytes(damaged)], tx.control_block,
                                         sighash_context=tx.context, annex=tx.context.annex)
