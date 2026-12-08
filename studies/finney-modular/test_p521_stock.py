"""P-521 Mersenne field identities in the published Register Script VM."""

import unittest

import p521
import p521_stock as field
from register_fips205 import byte, emit, static_repeat
from register_vm import Op, PolicyOp, _scan_success, policy_const, policy_op
from script_vm import ScriptFailure
from test_register_control import run_program


def execute(code, values):
    wire = b"".join(p521.encoded(v) for v in values)
    return run_program(code, wire, annex=b"\x50" + bytes(30_000))


class P521StockTests(unittest.TestCase):
    def test_canonical_field_encoding(self):
        code = (policy_const(14, p521.encoded(p521.P)) + emit(Op.READ, 6, p521.WIDTH)
                + field._verify_canonical(6))
        self.assertFalse(_scan_success(code, 0, len(code)))
        for value in (0, p521.P - 1):
            with self.subTest(value=value):
                self.assertGreater(execute(code, (value,)).decoded_positions, 0)
        for value in (p521.P, p521.P + 1, 1 << 527):
            with self.subTest(value=value), self.assertRaises(ScriptFailure):
                execute(code, (value,))

    def test_folded_difference_product(self):
        read = b"".join(emit(Op.READ, i, p521.WIDTH) for i in (0, 1, 2, 6))
        drop = static_repeat(field.LIMBS, policy_op(PolicyOp.TAKE, 9, byte(0)))
        code = read + field._slope_words() + field.relation((1, 2), [(1, 0)]) + drop
        self.assertFalse(_scan_success(code, 0, len(code)))

        # Cover propagation across a 64-bit boundary and across eight words
        # into the short ninth word. Reversing a-b exercises negative residues.
        p = p521.P
        cases = ((0, p - 1, 0), (p - 1, p - 1, 0), (p - 1, 0, p - 1),
                 (1 << 63, 1 << 64, 1), ((1 << 64) - 1, 1, 1 << 512),
                 ((1 << 512) - 1, 1 << 512, 1), (1 << 520, p - 1, p - 1))
        for m, a, b in cases:
            expected = m * (a - b) % p
            with self.subTest(m=m, a=a, b=b):
                self.assertGreater(execute(code, (expected, a, b, m)).decoded_positions, 0)
                # Alter both the inferred low quotient and a higher column
                # that preserves all 13 low bits when the residue does not wrap.
                for delta in (1, 1 << 256):
                    with self.subTest(delta=delta), self.assertRaises(ScriptFailure):
                        execute(code, ((expected + delta) % p, a, b, m))

    def test_complete_affine_chord(self):
        left = p521.G
        right = p521.add(left, left)
        result = p521.add(left, right)
        slope = (right[1] - left[1]) * pow(right[0] - left[0], -1, p521.P) % p521.P
        values = [*left, *right, *result, slope]
        code = b"".join(emit(Op.READ, i, p521.WIDTH) for i in range(6)) + field.chord_program()
        self.assertFalse(_scan_success(code, 0, len(code)))
        self.assertEqual(execute(code, values).budget_spent, 9583)

        for i in (4, 5, 6):
            with self.subTest(register=i), self.assertRaises(ScriptFailure):
                altered = values.copy()
                altered[i] = (altered[i] + 1) % p521.P
                execute(code, altered)
        # For equal x the slope equation alone can become 0=0.
        for y in (left[1], (-left[1]) % p521.P):
            with self.subTest(y=y), self.assertRaises(ScriptFailure):
                execute(code, (*left, left[0], y, *result, slope))
