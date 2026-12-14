"""Encoder checks for recent-distance symbols and the longest length class."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from .parse import build_parser, encode, parse
from .wire import DISTANCE_COUNT, LITERAL_COUNT, MAX_MATCH


class ParseTest(unittest.TestCase):
    def test_recent_and_long_matches(self):
        with TemporaryDirectory() as work:
            parser = build_parser(Path(work))
            script = bytes.fromhex("767e") * 20 + b"\x51"
            self.assertEqual(encode(script, parser).hex(), "290080630100000000618cc974e68f18d606630f")

            # The final offset must consider the match's inclusive endpoint.
            tokens = parse(b"A" * (MAX_MATCH + 1), parser, [8] * LITERAL_COUNT, [5] * DISTANCE_COUNT)
            self.assertEqual(tokens, [ord("A"), (MAX_MATCH, 1)])
