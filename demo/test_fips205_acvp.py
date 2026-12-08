"""Independent NIST ACVP SHA2-128s pure signature-verification cases.

The fixture preserves two test cases from the official FIPS 205 sigVer
sample corpus. Its source paths, blob IDs, and ACVP case IDs are recorded
in the JSON file so that the bytes can be checked against the source.
"""

import unittest

from fips205_adapter import ALGORITHM, SIG_BYTES, has_slh_dsa, verify
from fixtures import load_vector


class Fips205AcvpTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        if not has_slh_dsa():
            raise unittest.SkipTest("OpenSSL with SLH-DSA-SHA2-128s is required")

    def test_official_pure_positive_and_negative_cases(self) -> None:
        fixture = load_vector("fips205_acvp_sha2_128s.json")
        self.assertEqual(fixture["source"]["parameterSet"], ALGORITHM)
        self.assertEqual(fixture["source"]["signatureInterface"], "external")
        self.assertEqual(fixture["source"]["preHash"], "pure")
        self.assertEqual({case["tcId"] for case in fixture["tests"]}, {256, 258})
        for case in fixture["tests"]:
            with self.subTest(acvp_case=case["tcId"]):
                public_key = bytes.fromhex(case["pk"])
                message = bytes.fromhex(case["message"])
                context = bytes.fromhex(case["context"])
                signature = bytes.fromhex(case["signature"])
                self.assertEqual(len(signature), SIG_BYTES)
                self.assertEqual(
                    verify(public_key, message, signature, context=context),
                    case["expected"],
                )


if __name__ == "__main__":
    unittest.main()
