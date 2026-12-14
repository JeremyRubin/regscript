"""Replay the signed application fixtures on the declared-bank leaf."""

import json
import unittest

from deque_signatures import DIRECTORY, replay


class DequeSignatureTests(unittest.TestCase):
    def test_signed_spends(self):
        fixtures = sorted(DIRECTORY.glob("*.json"))
        self.assertEqual(len(fixtures), 19)
        for path in fixtures:
            with self.subTest(example=path.stem):
                _, _, _, result = replay(json.loads(path.read_text()))
                self.assertGreater(result.hash_calls, 0)
