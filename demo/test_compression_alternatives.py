"""Self-contained macro and copy encodings preserve the signed verifier program."""

import unittest

from compact_fips205 import compile_verifier
from compare_compression import encodings, decode_leaf
from literal_macros import decode_macros
from local_copy import decode_copy


class CompressionAlternativeTests(unittest.TestCase):
    def test_full_leaf_roundtrip_and_funding(self):
        compiled = compile_verifier(bytes(range(32)))
        for name, _, data, decode in encodings(compiled):
            with self.subTest(name=name):
                self.assertEqual(decode_leaf(data, decode, 9000), compiled.expanded_script)
                with self.assertRaises(ValueError):
                    decode_leaf(data, decode, len(data))

    def test_invalid_sources_and_bounds(self):
        # The payload calls macro 1; only macro 0 was declared.
        with self.assertRaises(ValueError):
            decode_macros(b"\x01\x01x\xf1", limit=10)
        with self.assertRaises(ValueError):
            decode_copy(b"\x81\x00", limit=10)
        # One literal 'x' followed by a distance-one overlapping copy.
        program = b"\x00x\x81\x00"
        self.assertEqual(decode_copy(program, limit=5), b"x" * 5)
        with self.assertRaises(ValueError):
            decode_copy(program, limit=4)
