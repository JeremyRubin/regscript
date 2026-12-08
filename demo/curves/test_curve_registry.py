"""Check assigned descriptors against independent curve and signature fixtures."""

import csv
import json
import unittest
from pathlib import Path

from curves.curve_registry import NAMED_DOMAINS, P521, REGISTRY, SECP256K1
from curves.custom_domain import decode_domain
from curves.fixture_signer import bip340
from curves.schnorr import challenge_scalar, check_bip340schnorr, equation_cost
from script_vm import ScriptFailure


class CurveRegistryTests(unittest.TestCase):
    def test_secp256k1_parameters(self):
        domain = decode_domain(REGISTRY[SECP256K1], lambda _: None)
        self.assertEqual((domain.width, domain.p, domain.a, domain.b, domain.gx, domain.gy, domain.n),
                         (32, bip340.p, 0, 7, *bip340.G, bip340.n))

    def test_p521_matches_explicit_spend_descriptor(self):
        fixtures = json.loads(Path(__file__).with_name("domains.json").read_text())
        self.assertEqual(REGISTRY[P521], bytes.fromhex(fixtures["p521"]))

    def test_bip340_vectors_and_tariffs(self):
        named = NAMED_DOMAINS[SECP256K1]
        explicit = decode_domain(REGISTRY[SECP256K1], lambda _: None)
        vectors = Path(__file__).resolve().parents[3] / "bip-0340" / "test-vectors.csv"
        with vectors.open(newline="") as stream:
            for vector in csv.DictReader(stream):
                public = bytes.fromhex(vector["public key"])
                message = bytes.fromhex(vector["message"])
                signature = bytes.fromhex(vector["signature"])
                for domain, cost in ((named, 50), (explicit, 5_184)):
                    with self.subTest(index=vector["index"], curve_id=domain.curve_id):
                        charges = []
                        if len(message) != 32:
                            with self.assertRaisesRegex(ScriptFailure, "operand length"):
                                check_bip340schnorr(domain, public, signature, message, debit=charges.append)
                            self.assertEqual(charges, [])
                            continue
                        valid = check_bip340schnorr(domain, public, signature, message, debit=charges.append)
                        self.assertEqual(valid, vector["verification result"] == "TRUE")
                        self.assertEqual(charges, [cost])

    def test_challenge_expansion_truncation_and_reduction(self):
        short = decode_domain(bytes((1, 15, 0, 1, 0, 1, 7)), lambda _: None)
        for curve, expected in (
            (short, "02"),
            (NAMED_DOMAINS[P521], "012a29adc001d439fc435156eb6a0f3356fc672e25338a893847f3910de75967"
                                  "a3a57d1726973fe86e43dde530c9397dd536b64059a05d47d1906567ce8e87a7ceea"),
        ):
            with self.subTest(width=curve.width):
                x = curve.gx.to_bytes(curve.width, "big")
                self.assertEqual(challenge_scalar(curve, x, x, bytes(range(32))), int(expected, 16))

    def test_p521_tariff_distinguishes_source(self):
        explicit = decode_domain(REGISTRY[P521], lambda _: None)
        self.assertEqual(equation_cost(explicit), 53_784)
        self.assertEqual(equation_cost(NAMED_DOMAINS[P521]), 768)
