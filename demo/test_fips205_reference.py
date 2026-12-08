"""Independent FIPS 205 trace checks against standard verification data."""

from hashlib import sha256
import unittest
from unittest.mock import patch

from fips205_reference import trace_standard
from fixtures import load_vector


class Fips205ReferenceTests(unittest.TestCase):
    def test_official_acvp_verification_cases(self):
        data = load_vector("fips205_acvp_sha2_128s.json")
        for case in data["tests"]:
            with self.subTest(tc_id=case["tcId"]):
                public_key = bytes.fromhex(case["pk"])
                blocks = 0

                def count_hash(message):
                    nonlocal blocks
                    blocks += (len(message) + 9 + 63) // 64
                    return sha256(message)

                with patch("fips205_reference.sha256", count_hash):
                    trace = trace_standard(
                        public_key,
                        bytes.fromhex(case["message"]),
                        bytes.fromhex(case["signature"]),
                        context=bytes.fromhex(case["context"]),
                    )
                self.assertEqual(trace.sha256_blocks, blocks)
                self.assertEqual(trace.valid, case["expected"])
                if trace.valid:
                    self.assertEqual(trace.computed_root, public_key[16:])


if __name__ == "__main__":
    unittest.main()
