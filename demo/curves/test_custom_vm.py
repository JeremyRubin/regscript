"""Full custom-curve spends and execution rules of the curve instructions."""

import json
import unittest

import p521

from curves.custom_domain import decode_domain
from fips205_spend import make_p2mr_transaction
from fixtures import load_vector
from register_fips205 import ITERATION, byte, deque_verifier, static_repeat, zeros
from register_stream import _replay_program
from register_vm import DEQUE_LEAF_VERSION, register_work_budget, STACK_LEAF_VERSION, PolicyOp, _scan_success, execute_register, policy_const, policy_if, policy_op
from curves.run import HERE, WIDE_SIGNERS, compile_program, descriptor, measure
from curves.schnorr import challenge_scalar, check_bip340schnorr
from script_vm import ScriptFailure
from test_register_control import expected
from witness_stream import pack_stream


def execute(code, signature=b"", annex=None):
    tx = make_p2mr_transaction(code, annex, leaf_version=STACK_LEAF_VERSION, output_scriptpubkey=None)
    return execute_register(code, pack_stream(signature), tx.control_block, sighash_context=tx.context, annex=annex)


class CustomVMTests(unittest.TestCase):
    def test_published_fips_spend_uses_general_starting_allowance(self):
        fixture = load_vector("fips205_deque_spend.json")
        sample = fixture["unpadded"]
        public = bytes.fromhex(fixture["public_key_hex"])
        result = _replay_program(public, deque_verifier(public), sample, DEQUE_LEAF_VERSION)
        self.assertEqual(result, {field: sample[field] for field in result})
        self.assertEqual(result["work"] + result["remaining"], register_work_budget(sample["witness_bytes"]))

    def test_two_p521_cosigners_pay_full_price_across_reload(self):
        signer = WIDE_SIGNERS["p521"]
        first = compile_program(None, signer.public_key(3))
        both = first + compile_program(1, signer.public_key(11))

        def signed(code, secrets, annex=None):
            tx = make_p2mr_transaction(code, annex, leaf_version=STACK_LEAF_VERSION,
                                       output_scriptpubkey=None)
            digest = tx.context.digest(code, 0xffffffff)
            signatures = b"".join(signer.sign(secret, digest) for secret in secrets)
            return execute(code, signatures, annex)

        single_work = signed(first, (3,), b"\x50" + bytes(342)).budget_spent
        with self.assertRaisesRegex(ScriptFailure, "work budget exhausted"):
            signed(both, (3, 11))
        both_work = signed(both, (3, 11), b"\x50" + bytes(1000)).budget_spent
        self.assertEqual(single_work, 3039)
        # Two complete checks plus one numbered load.
        self.assertEqual(both_work, 2 * single_work + 1)

    def test_success_scan_treats_curve_parameters_as_literal_data(self):
        opaque = bytes.fromhex("01 f0 b1 23 ff 50 f0")
        load = policy_op(PolicyOp.LOADCURVE, 0) + opaque
        self.assertFalse(_scan_success(load, 0, len(load)))
        self.assertGreater(execute(policy_if(zeros(0), load)).decoded_positions, 0)
        with self.assertRaises(ScriptFailure):
            execute(load)
        with self.assertRaises(ScriptFailure):
            _scan_success(load[:-1], 0, len(load) - 1)
        invalid = policy_op(PolicyOp.LOADCURVE, 0) + bytes([67]) + bytes(6 * 67)
        self.assertGreater(execute(policy_if(zeros(0), invalid)).decoded_positions, 0)
        with self.assertRaisesRegex(ScriptFailure, "invalid curve width"):
            execute(invalid)
        for marker in (b"\xb1\x23", b"\xb0\x21", b"\xb0\x22"):
            self.assertTrue(_scan_success(marker, 0, len(marker)))

    def test_curve_override_is_local_to_the_executing_input_and_arm(self):
        load = policy_op(PolicyOp.LOADCURVE, 0) + bytes((1, 15, 0, 1, 0, 1, 7))
        args = policy_const(2, bytes((0, 1))) + policy_const(3, bytes(32))
        check = policy_op(PolicyOp.BIP340SCHNORR, 1, byte(0), 2, 3)
        execute(args + load + check + expected(1, b"\x01"))
        with self.assertRaisesRegex(ScriptFailure, "operand length"):
            execute(args + policy_if(zeros(0), load) + check)
        with self.assertRaisesRegex(ScriptFailure, "operand length"):
            execute(args + check)

    def test_even_lift_and_fixed_work_on_composite_and_unsupported_moduli(self):
        # x=0 on this composite modulus lifts to y=14. The arithmetic
        # trace with (r,s)=(0,1) ends at the finite point (0,14).
        ring = decode_domain(bytes((1, 15, 0, 1, 0, 1, 7)), lambda _: None)
        unsupported = decode_domain(bytes((1, 17, 2, 2, 0, 6, 19)), lambda _: None)
        for domain, px, signature, valid in (
            (ring, 0, bytes((0, 1)), True),
            (ring, 0, bytes((0, 2)), False),
            (ring, 2, bytes((0, 1)), False),  # The exponent misses both roots of 9.
            (unsupported, 0, bytes((0, 1)), False),
            (ring, 15, bytes((0, 1)), False),
            (ring, 0, bytes((15, 1)), False),
            (ring, 0, bytes((0, 7)), False),
        ):
            with self.subTest(domain=domain, pk=px, sig=signature):
                charges = []
                self.assertEqual(check_bip340schnorr(domain, bytes([px]), signature,
                                                     bytes(32), debit=charges.append), valid)
                self.assertEqual(charges, [253])
        for key, signature in ((b"", bytes(2)), (b"\x00", bytes(1)), (b"\x00", bytes(3))):
            with self.subTest(key=key, sig=signature), self.assertRaisesRegex(ScriptFailure, "operand length"):
                check_bip340schnorr(ring, key, signature, bytes(32), debit=lambda _: None)

    def test_reloaded_curve_persists_across_iterations(self):
        first = bytes((1, 17, 2, 2, 0, 6, 19))
        second = bytes((1, 15, 0, 1, 0, 1, 7))
        load = policy_op(PolicyOp.LOADCURVE, 0)
        args = policy_const(2, bytes((0, 1))) + policy_const(3, bytes(32))
        check = policy_op(PolicyOp.BIP340SCHNORR, 1, byte(0), 2, 3)
        verify_second = check + expected(1, b"\x01")
        loop = static_repeat(2, policy_op(PolicyOp.TRUTH, 4, ITERATION),
                             policy_if(4, verify_second, load + second))
        code = args + load + first + check + expected(1, b"") + loop + verify_second
        self.assertFalse(_scan_success(code, 0, len(code)))
        self.assertGreater(execute(code, annex=b"\x50" + bytes(150)).decoded_positions, 0)

    def test_schnorr_spend_on_transformed_curve(self):
        # Isomorphism (x,y) -> (u²x,u³y) changes a,b and the generator.
        # Sign over the new TapLeaf with a different generator and key.
        u, p, n = 5, p521.P, p521.N

        def transform(point):
            return u**2 * point[0] % p, u**3 * point[1] % p

        w = p521.WIDTH
        fields = (p, u**4 * p521.A % p, u**6 * p521.B % p, *transform(p521.G), n)
        custom = bytes([w]) + b"".join(map(p521.encoded, fields))
        d, k = 19, 29  # Public, single-test signing values.
        px, py = transform(p521.multiply(d))
        if py & 1:
            d = n - d
        rx, ry = transform(p521.multiply(k))
        if ry & 1:
            k = n - k
        public = p521.encoded(px)
        code = compile_program(custom, public)
        self.assertFalse(_scan_success(code, 0, len(code)))
        annex = b"\x50" + bytes(250_000)
        tx = make_p2mr_transaction(code, annex, leaf_version=STACK_LEAF_VERSION, output_scriptpubkey=None)
        msg = tx.context.digest(code, 0xffffffff)
        e = challenge_scalar(decode_domain(custom, lambda _: None), p521.encoded(rx), public, msg)
        signature = p521.encoded(rx) + p521.encoded((k + e * d) % n)
        self.assertGreater(execute(code, signature, annex).decoded_positions, 0)

    def test_signed_spends_and_transcript_binding(self):
        for name, record in json.loads((HERE / "receipts.json").read_text()).items():
            with self.subTest(profile=name):
                self.assertEqual(measure(name, record), record)
                code = compile_program(descriptor(name), bytes.fromhex(record["public_key"]))
                signature = bytes.fromhex(record["signature"])
                annex = bytes([0x50]) + bytes(record["annex_bytes"] - 1) if record["annex_bytes"] else None
                with self.assertRaisesRegex(ScriptFailure, "verification failed"):
                    execute(code, signature[:-1] + bytes([signature[-1] ^ 1]), annex)
                if annex is not None:
                    with self.assertRaisesRegex(ScriptFailure, "verification failed"):
                        execute(code, signature, annex + b"\x00")


if __name__ == "__main__":
    unittest.main()
