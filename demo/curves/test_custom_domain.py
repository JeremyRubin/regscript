"""Explicit domain encoding and deterministic residue-ring arithmetic."""

import json
import unittest
from pathlib import Path

from curves.custom_domain import INFINITY, affine, decode_domain, jacobian_add, jacobian_double, joint_multiply


def load(blob):
    return decode_domain(blob, lambda work: None)


class CustomDomainTests(unittest.TestCase):
    def test_prime_field_group_arithmetic(self):
        # All nineteen affine/identity points in the generator's orbit on F17.
        domain = load(bytes((1, 17, 2, 2, 0, 6, 19)))
        orbit = (None, (0, 6), (9, 1), (6, 3), (7, 6), (10, 11), (3, 1), (13, 10),
                 (5, 16), (16, 13), (16, 4), (5, 1), (13, 7), (3, 16), (10, 6),
                 (7, 11), (6, 14), (9, 16), (0, 11))
        for s in range(20):
            for e in range(20):
                self.assertEqual(joint_multiply(domain, s, orbit[1], e, orbit[2]),
                                 orbit[(s + 2 * e) % 19])

    def test_ring_and_raw_scalar(self):
        # Odd composite p, singular curve, arbitrary n and points of small
        # order are all permitted. The emitted arithmetic uses raw scalars.
        singular = load(bytes((1, 9, 0, 0, 0, 0, 2)))
        self.assertIsNone(joint_multiply(singular, 1, (0, 0), 1, (0, 0)))
        d = load(bytes((1, 15, 0, 1, 0, 1, 7)))
        self.assertEqual(joint_multiply(d, 1, (0, 1), 1, (2, 3)), (14, 0))
        self.assertEqual(joint_multiply(d, 1, (0, 1), 7, (0, 1)), (0, 14))
        self.assertEqual(joint_multiply(d, 1, (0, 1), 0, (0, 1)), (0, 1))
        self.assertIsNone(joint_multiply(d, 1, (0, 1), 1, (5, 6)))

    def test_projective_edge_cases(self):
        d = load(bytes((1, 35, 0, 1, 0, 1, 7)))
        self.assertEqual(jacobian_add(d, (0, 1, 1), (0, 6, 1)), INFINITY)
        self.assertEqual(jacobian_double(d, (1, 5, 7)), INFINITY)
        self.assertIsNone(affine(d, INFINITY))
        self.assertEqual(affine(d, (0, 8, 2)), (0, 1))

    def test_descriptor_shape(self):
        valid = bytes((1, 17, 2, 2, 0, 6, 19))
        for blob in (b"", valid[:-1], valid + b"\x00", bytes([67]) + bytes(402),
                     bytes([2]) + b"".join(bytes([0, field]) for field in valid[1:]),
                     bytes((1, 3, 0, 1, 0, 1, 2)), bytes((1, 16, 0, 1, 0, 1, 2)),
                     bytes((1, 17, 17, 2, 0, 6, 19)), bytes((1, 17, 2, 2, 0, 7, 19)),
                     bytes((1, 17, 2, 2, 0, 6, 1))):
            with self.subTest(blob=blob), self.assertRaises(ValueError):
                load(blob)
        fixtures = json.loads(Path(__file__).with_name("domains.json").read_text())
        for name, width, work in (("finney384", 48, 181), ("p521", 66, 374)):
            charges = []
            curve = decode_domain(bytes.fromhex(fixtures[name]), charges.append)
            self.assertEqual(curve.width, width)
            self.assertEqual(sum(charges), work)
