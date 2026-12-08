"""Finney-384/SHA256x2 signing and Register Script challenge checks."""

import unittest
from hashlib import sha256

import finney384 as curve
from finney_register import challenge_program
from fips205_spend import make_p2mr_transaction
from register_fips205 import emit
from register_vm import Op, STACK_LEAF_VERSION, execute_register
from script_vm import ScriptFailure
from witness_stream import pack_stream


# Generated with the Go signer at Roasbeef/finneycurves revision
# 41a059df945280752bc9578a394bfcdfa5e3d534, substituting this profile's
# tagged SHA256x2 function for its SHA-384 function.
VECTORS = (
    (3, bytes(48), bytes(32),
     "16c327671fb0fdcd32f85286ae0c83a2c93dedab1b3a129a2954a829f0826b14bba538a6f23c0022a2475d620bba1db0",
     "83c2bf78a6b6d7717c9b547a37692d9000c20127f99eba45bb449ecd514eac3d22501b94f1eca84c0bde374d922686db"
     "ab368384c58f810da5c3787a5221ec16f89cce6bcb81aae08ab2686bd4dc2edef528539f97fcc386d01c38ad57f74790"),
    (17, bytes(range(48)), b"Finney-384 test",
     "23e72b588ae35426144e14c4a92f58bc5934c8ca8ce8957951b65ada9c13a7327e00335cd60e2b236879a51ae77f93b8",
     "c7dae69fabfc032b3452789b8fe6db0be0655532b83f84be3f08a8b993542fd0c1f584c8f6717d6a293241efeb5f051f"
     "0cc3e6ed73ff2d75787c21a870948345deff5c1f830c90ab37ca09614ac3844541f9a1cc2ccc9969579da91096a6242b"),
)


class Finney384Test(unittest.TestCase):
    def test_sha256_pair_signatures(self):
        for secret, aux, message, public_hex, signature_hex in VECTORS:
            with self.subTest(secret=secret):
                public, signature = bytes.fromhex(public_hex), bytes.fromhex(signature_hex)
                self.assertEqual(curve.public_key(secret), public)
                self.assertEqual(curve.sign(secret, message, aux), signature)
                self.assertTrue(curve.verify(public, message, signature))
                self.assertFalse(curve.verify(public, message + b"\x00", signature))

    def test_original_sha384_signature_is_rejected(self):
        _, _, message, public_hex, _ = VECTORS[0]
        original = bytes.fromhex(
            "f0457f869835301129bef9fe3fac01e6b9a44944bfbc70041e0840a185e9110de188cccd8e81c5d8e0eb7c930225a51e81"
            "43390351c93c09d91af74c07051f757ec1331075973c37745d701b29d3a95925d908407eaab997b68c41dc381f59c7"
        )
        self.assertFalse(curve.verify(bytes.fromhex(public_hex), message, original))

    def test_schnorr_encodings_and_nonce(self):
        secret, _, message, public_hex, signature_hex = VECTORS[0]
        public, signature = bytes.fromhex(public_hex), bytes.fromhex(signature_hex)
        for invalid in (public[:-1], curve.encoded(0), curve.encoded(curve.P)):
            self.assertFalse(curve.verify(invalid, message, signature))
        rx, s = signature[:48], int.from_bytes(signature[48:], "big")
        d = curve.N - secret if curve.multiply(secret)[1] & 1 else secret
        ed = curve.challenge(rx, public, message) * d
        for invalid in (signature[:-1], curve.encoded(curve.P) + signature[48:],
                        rx + curve.encoded(curve.N), rx + curve.encoded(ed % curve.N),
                        rx + curve.encoded((2 * ed - s) % curve.N)):
            # The last two values produce the identity and the odd-y nonce.
            self.assertFalse(curve.verify(public, message, invalid))

    def test_register_challenge(self):
        _, _, _, public_hex, signature_hex = VECTORS[0]
        public = bytes.fromhex(public_hex)
        rx = bytes.fromhex(signature_hex)[:48]
        fragment = challenge_program(public)
        self.assertEqual(len(fragment), 143)
        code = (emit(Op.READ, 0, 48) + fragment +
                emit(Op.READ, 1, 48) + emit(Op.VERIFY_EQUAL, 0, 1))
        tx = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION)
        transcript = rx + public + tx.context.digest(code, 0xffffffff)
        first = sha256(b"P2MR/Finney384-SHA256x2/v1/challenge/1").digest()
        second = sha256(b"P2MR/Finney384-SHA256x2/v1/challenge/2").digest()
        expected = sha256(first * 2 + transcript).digest() + sha256(second * 2 + transcript).digest()[:16]

        def run(tx, expected):
            return execute_register(code, pack_stream(rx + expected), tx.control_block,
                                    sighash_context=tx.context, annex=tx.context.annex)

        result = run(tx, expected)
        self.assertEqual((result.hash_calls, result.hash_compression_blocks), (2, 8))
        # 68 units for the fragment, plus two reads and a 48-byte equality check.
        self.assertEqual(result.budget_spent, 77)
        for offset in (0, 47):
            changed = bytearray(expected)
            changed[offset] ^= 1
            with self.subTest(offset=offset), self.assertRaisesRegex(ScriptFailure, "equality"):
                run(tx, bytes(changed))
        changed_tx = make_p2mr_transaction(code, b"\x50", leaf_version=STACK_LEAF_VERSION)
        with self.assertRaisesRegex(ScriptFailure, "equality"):
            run(changed_tx, expected)
