"""P-521 encoding, signature transcript, and authenticated window boundaries."""

import json
import unittest
from pathlib import Path

import p521
import projective
import signed_windows
from finney_spend import TEST_SECRET
from fips205_spend import make_p2mr_transaction
from register_fips205 import emit
from register_vm import Op, STACK_LEAF_VERSION, _scan_success, execute_register, policy_const
from script_vm import ScriptFailure
from witness_stream import pack_stream


class P521Tests(unittest.TestCase):
    def test_group_and_xonly_signature(self):
        self.assertEqual(p521.G[1]**2 % p521.P,
                         (p521.G[0]**3 - 3 * p521.G[0] + p521.B) % p521.P)
        self.assertIsNone(p521.multiply(p521.N))
        public = p521.public_key(TEST_SECRET)
        message = bytes(32)
        signature = p521.sign(TEST_SECRET, message)
        self.assertTrue(p521.verify(public, message, signature))
        self.assertFalse(p521.verify(public, message, signature[:66] + p521.encoded(p521.N)))
        self.assertFalse(p521.verify(public, message, p521.encoded(p521.P) + signature[66:]))
        self.assertFalse(p521.verify(public, bytes([1]) + message[1:], signature))
        self.assertFalse(p521.verify(public, message, signature[1:]))

    def test_challenge_transcript(self):
        # Compare the full 521-bit number against the independent host hash for
        # different registered sighashes. The highest nine bits cross a byte.
        public = p521.public_key(TEST_SECRET)
        observed = set()
        for i in range(32):
            rx = p521.encoded(i)
            code = policy_const(0, rx) + p521.challenge_program(public)
            code += emit(Op.READ, 6, p521.WIDTH) + emit(Op.VERIFY_EQUAL, 0, 6)
            tx = make_p2mr_transaction(code, None, leaf_version=STACK_LEAF_VERSION)
            digest = tx.context.digest(code, 0xffffffff)
            expected = p521.tagged_hash(b"challenge", rx + public + digest)
            result = execute_register(code, pack_stream(expected), tx.control_block,
                                      sighash_context=tx.context)
            self.assertGreater(result.decoded_positions, 0)
            observed.add(expected[0])
            if len(observed) == 2:
                break
        self.assertEqual(observed, {0, 1})

    def test_even_nonce_for_both_signature_only_verifiers(self):
        public = p521.public_key(TEST_SECRET)
        _, y = p521.multiply(TEST_SECRET)
        secret = p521.N - TEST_SECRET if y & 1 else TEST_SECRET
        # The chosen k gives an odd-y nonce with the generator's x coordinate.
        k = 1 if p521.G[1] & 1 else p521.N - 1
        rx = p521.encoded(p521.G[0])
        annex = b"\x50" + bytes(1_000_000)
        for lift in (True, False):
            with self.subTest(mersenne_lift=lift):
                code = projective.program(public, curve=p521, challenge_script=p521.challenge_program,
                                          mersenne_lift=lift)
                tx = make_p2mr_transaction(code, annex, leaf_version=STACK_LEAF_VERSION)
                message = tx.context.digest(code, 0xffffffff)

                def verify(signature):
                    return execute_register(code, pack_stream(signature), tx.control_block,
                                            sighash_context=tx.context, annex=annex)

                self.assertGreater(verify(p521.sign(TEST_SECRET, message)).decoded_positions, 0)
                s = (k + p521.challenge(rx, public, message) * secret) % p521.N
                with self.assertRaises(ScriptFailure):
                    verify(rx + p521.encoded(s))
                with self.assertRaises(ScriptFailure):
                    verify(rx + p521.encoded(p521.N))

    def test_table_spend_binds_openings_and_high_bits(self):
        record = json.loads(Path(__file__).with_name("receipts.json").read_text())["p521-signed8"]
        public = bytes.fromhex(record["public_key"])
        tables = signed_windows.PublicTables(public, 8, p521)
        self.assertEqual(tables.widths, [8] * 64 + [9])
        self.assertEqual(tables.offsets.bits, 9)
        code = signed_windows.program(tables, p521.challenge_program)
        self.assertFalse(_scan_success(code, 0, len(code)))
        annex = b"\x50" + bytes(record["annex_bytes"] - 1)
        tx = make_p2mr_transaction(code, annex, leaf_version=STACK_LEAF_VERSION, output_scriptpubkey=None)
        digest = tx.context.digest(code, 0xffffffff)
        self.assertEqual(record["sighash"], digest.hex())
        sig = bytes.fromhex(record["signature"])
        wire = signed_windows.witness_stream(tables, digest, sig)

        def verify(payload):
            return execute_register(code, pack_stream(payload), tx.control_block,
                                    sighash_context=tx.context, annex=annex)

        self.assertEqual(verify(wire).budget_spent, record["work"])
        first_window = 2 * p521.WIDTH + 2 + 4 * p521.WIDTH + 9 * 32
        for field, start in (("response high bits", p521.WIDTH), ("window x", first_window),
                             ("slope", first_window + p521.WIDTH),
                             ("sibling", first_window + 2 * p521.WIDTH)):
            with self.subTest(field=field), self.assertRaises(ScriptFailure):
                damaged = bytearray(wire)
                damaged[start] ^= 0x80
                verify(bytes(damaged))
