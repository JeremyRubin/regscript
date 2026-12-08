"""Direct group arithmetic, final parity, and slope proof binding."""

import unittest

import affine
import projective
from finney384 import G, N, P, WIDTH, add, challenge, encoded, multiply, public_key, sign
from finney_spend import TEST_SECRET
from fips205_spend import make_p2mr_transaction
from register_fips205 import emit
from register_vm import Op, STACK_LEAF_VERSION, execute_register, policy_const
from script_vm import ScriptFailure
from test_register_control import run_program
from witness_stream import pack_stream


class DirectTests(unittest.TestCase):
    def test_rescaled_projective_steps(self):
        constants = (policy_const(projective.ZERO, encoded(0)) + policy_const(projective.ONE, encoded(1))
                     + policy_const(projective.MODULUS, encoded(P)))
        for left, right in ((None, G), (G, G), (G, (G[0], -G[1] % P)), (G, multiply(2))):
            for z in (1, 7, P - 1):
                x, y = left or (0, 0)
                scale = z if left else 0
                code = constants + b"".join(policy_const(i, encoded(v)) for i, v in enumerate((
                    x * scale**2 % P, y * scale**3 % P, scale, *right)))
                code += projective._mixed_add()
                result = add(left, right)
                if result is None:
                    code += emit(Op.VERIFY_EQUAL, 2, projective.ZERO)
                else:
                    code += (policy_const(3, encoded(result[0])) + policy_const(4, encoded(result[1]))
                             + projective._mul(5, 2, 2) + projective._mul(6, 2, 5)
                             + projective._mul(5, 5, 3) + projective._mul(6, 6, 4)
                             + emit(Op.VERIFY_EQUAL, 0, 5) + emit(Op.VERIFY_EQUAL, 1, 6))
                with self.subTest(left=left, right=right, z=z):
                    self.assertGreater(run_program(code, annex=b"\x50" + bytes(4000)).decoded_positions, 0)

    def test_rejects_odd_nonce_and_noncanonical_scalar(self):
        public = public_key(TEST_SECRET)
        secret = TEST_SECRET if multiply(TEST_SECRET)[1] % 2 == 0 else N - TEST_SECRET
        self.assertEqual(G[1] % 2, 1)
        annex = b"\x50" + bytes(500_000)
        for supply_y in (False, True):
            code = projective.program(public, supply_y=supply_y)
            tx = make_p2mr_transaction(code, annex, leaf_version=STACK_LEAF_VERSION)
            digest = tx.context.digest(code, 0xffffffff)
            valid = projective.witness_stream(sign(TEST_SECRET, digest), supply_y=supply_y)

            def verify(wire):
                return execute_register(code, pack_stream(wire), tx.control_block, sighash_context=tx.context,
                                        annex=annex)

            self.assertGreater(verify(valid).decoded_positions, 0)
            # k=1 gives the right x and satisfies the scalar equation with odd y.
            rx = encoded(G[0])
            odd = rx + encoded((1 + challenge(rx, public, digest) * secret) % N)
            tampered = [odd + (encoded(G[1]) if supply_y else b""),
                        valid[:WIDTH] + encoded(N) + valid[2 * WIDTH:]]
            if supply_y:
                tampered.extend((valid[:2 * WIDTH] + encoded(P), valid[:2 * WIDTH] + encoded(0)))
            for case in tampered:
                with self.subTest(supply_y=supply_y), self.assertRaises(ScriptFailure):
                    verify(case)

    def test_affine_slope_binding(self):
        public = public_key(TEST_SECRET)
        code = affine.program(public, 6)
        annex = b"\x50" + bytes(160_000)
        tx = make_p2mr_transaction(code, annex, leaf_version=STACK_LEAF_VERSION)
        digest = tx.context.digest(code, 0xffffffff)
        wire = affine.witness_stream(public, digest, sign(TEST_SECRET, digest), 6)
        def verify(payload):
            return execute_register(code, pack_stream(payload), tx.control_block,
                                    sighash_context=tx.context, annex=annex)

        self.assertGreater(verify(wire).decoded_positions, 0)
        with self.assertRaises(ScriptFailure):
            verify(wire[:2 * WIDTH] + encoded(P) + wire[3 * WIDTH:])



if __name__ == "__main__":
    unittest.main()
