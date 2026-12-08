"""Exercise the Finney-384 field identities through authenticated Register Script."""

import unittest

import finney_mul as mul
from finney384 import G, P, WIDTH, add, encoded, multiply
from finney_field import chord_program, chord_witness
from fips205_spend import make_p2mr_transaction
from register_fips205 import emit
from register_vm import Op, STACK_LEAF_VERSION, execute_register
from script_vm import ScriptFailure
from witness_stream import pack_stream


def execute(code, payload):
    annex = b"\x50" + bytes(8192)
    tx = make_p2mr_transaction(code, annex, leaf_version=STACK_LEAF_VERSION)
    return execute_register(code, pack_stream(payload), tx.control_block,
                            sighash_context=tx.context, annex=annex)


class FinneyFieldTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        read_points = b"".join(emit(Op.READ, reg, WIDTH) for reg in range(6))
        cls.chord = read_points + chord_program()

    def test_chord_rejects_noncanonical_result(self):
        # 3G + (-2G) = G. Its x coordinate has two field-equivalent BE48 encodings.
        left = multiply(3)
        x, y = multiply(2)
        right = x, P - y
        self.assertEqual(add(left, right), G)
        for x3 in (G[0], G[0] + P):
            result = x3, G[1]
            coordinates = b"".join(map(encoded, (*left, *right, *result)))
            proof = chord_witness(left, right, result)
            with self.subTest(x3=x3):
                if x3 == G[0]:
                    execute(self.chord, coordinates + proof)
                else:
                    with self.assertRaisesRegex(ScriptFailure, "policy verification failed"):
                        execute(self.chord, coordinates + proof)

    def test_chord_rejects_equal_x_before_reading_slope(self):
        for y in (G[1], P - G[1]):
            points = (*G, G[0], y, *G)
            with self.subTest(y=y), self.assertRaisesRegex(ScriptFailure, "policy verification failed"):
                execute(self.chord, b"".join(map(encoded, points)))

    def test_product_residue_and_quotient(self):
        # Exercise full words, the signed comparison boundary, and borrows
        # across zero words in the field difference.
        code = b"".join((
            *(emit(Op.READ, i, WIDTH) for i in (0, 1, 2, 6)),
            mul.slope_limbs(), mul.mul_relation_program((1, 2), [(1, 0)]), mul.drop_limbs(),
        ))
        cases = ((P - 1, P - 1, 0), (P - 1, 0, P - 1), (0, 0, P - 1),
                 ((1 << 64) - 1, 1 << 320, 1), (1 << 63, 1, 1 << 320))
        for slope, a, b in cases:
            with self.subTest(slope=slope, a=a, b=b):
                residue = slope * (a - b) % P
                values = b"".join(map(encoded, (residue, a, b, slope)))
                proof = mul.mul_relation_witness(slope, a - b, [(1, residue)])
                execute(code, values + proof)
                for offset in (0, WIDTH // 2, WIDTH):
                    altered = bytearray(proof)
                    altered[offset] ^= 1
                    with self.assertRaisesRegex(ScriptFailure, "register equality failed"):
                        execute(code, values + altered)
                changed_residue = encoded((residue + 1) % P) + values[WIDTH:]
                with self.assertRaisesRegex(ScriptFailure, "register equality failed"):
                    execute(code, changed_residue + proof)
