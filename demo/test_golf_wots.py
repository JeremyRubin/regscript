"""Exercise the signed WOTS transcript and the bits omitted from its chains."""

from dataclasses import replace
from hashlib import sha256
from subprocess import CompletedProcess
import unittest
from unittest.mock import patch

from fixtures import WOTS_VECTOR_RECOVERY_KEY, load_vector
import golf_wots as wots
from fips205_spend import make_p2mr_transaction
from p2mr_hybrid_signatures import tapleaf
from register_fips205 import stack_program
from register_vm import STACK_LEAF_VERSION, execute_register
from script_vm import ScriptFailure
from witness_stream import pack_stream


def chain(seed, lane, state, start, stop):
    for step in range(start, stop):
        state = sha256(seed + bytes([lane, step]) + state).digest()[:16]
    return state


class GolfWotsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.vector = load_vector("golf_wots_spend.json")
        cls.sibling = tapleaf(stack_program(WOTS_VECTOR_RECOVERY_KEY), leaf_version=STACK_LEAF_VERSION)

    def test_invalid_helper_candidate_burns_reserved_key(self):
        key = wots.OneTimeKey(wots.FULL_SUM_27)
        response = CompletedProcess([], 0, stdout=bytes(16))
        with patch.object(wots.subprocess, "run", return_value=response):
            with self.assertRaisesRegex(ValueError, "invalid candidate"):
                key.sign_once(bytes(32), nonce_search="test-helper")
        with self.assertRaisesRegex(ValueError, "retired"):
            key.sign_once(bytes(32))

    def test_signed_witness_and_fips_sibling(self):
        v = self.vector
        self.assertEqual(bytes.fromhex(v["sibling_hex"]), self.sibling)
        result = wots.replay(v)
        self.assertEqual((result["signature_bytes"], result["program_bytes"],
                          result["witness_bytes"], result["work"]), (480, 85, 620, 493))

        seed = bytes.fromhex(v["public_seed_hex"])
        signature = bytes.fromhex(v["signature_hex"])
        commitment = bytes.fromhex(v["commitment_hex"])
        code = bytes.fromhex(v["program_hex"])
        tx = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION, sibling_hash=self.sibling)
        digest = tx.context.digest(code, 0xffffffff)
        encoded = sha256(digest + signature[:16]).digest()[:16].hex()
        self.assertEqual(encoded[29:], "000")
        digits = [int(nibble, 16) for nibble in encoded[:29]]
        self.assertEqual(sum(digits), 295)
        states = [signature[offset:offset+16] for offset in range(16, len(signature), 16)]
        endpoints = [chain(seed, i, state, d, 15) for i, (state, d) in enumerate(zip(states, digits))]
        self.assertEqual(sha256(seed + bytes.fromhex("01270000") + b"".join(endpoints)).digest(),
                         commitment)

        args = pack_stream(seed + signature)
        changed = replace(tx.context, sha_outputs=bytes(32))
        self.assertFalse(wots.verify(seed, commitment, changed.digest(code, 0xffffffff), signature))
        with self.assertRaises(ScriptFailure):
            execute_register(code, args, tx.control_block, sighash_context=changed)
        changed_control = tx.control_block[:1] + bytes(32)
        with self.assertRaisesRegex(ScriptFailure, "commitment mismatch"):
            execute_register(code, args, changed_control, sighash_context=tx.context)

    def test_nonzero_tail_rejected_even_with_correct_sum_and_chain_endpoints(self):
        seed = bytes(range(16))
        secrets = [sha256(b"test only / omitted bits" + bytes([i])).digest()[:16] for i in range(29)]
        endpoints = [chain(seed, i, x, 0, 15) for i, x in enumerate(secrets)]
        commitment = sha256(seed + bytes.fromhex("01270000") + b"".join(endpoints)).digest()
        code = wots.program(commitment)
        tx = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION, sibling_hash=self.sibling)
        digest = tx.context.digest(code, 0xffffffff)

        # This recorded candidate has the required sum and exactly the funded round count.
        randomizer = (1143).to_bytes(16, "big")
        challenge = sha256(digest + randomizer).digest()[:16].hex()
        digits = [int(nibble, 16) for nibble in challenge[:29]]
        self.assertEqual((sum(digits), challenge[29:]), (295, "d32"))
        states = [chain(seed, i, x, 0, d) for i, (x, d) in enumerate(zip(secrets, digits))]
        signature = randomizer + b"".join(states)
        self.assertFalse(wots.verify(seed, commitment, digest, signature))
        with self.assertRaisesRegex(ScriptFailure, "equality"):
            execute_register(code, pack_stream(seed + signature), tx.control_block, sighash_context=tx.context)

    def test_full_sum_signed_vectors(self):
        profiles = [
            (wots.FULL_SUM_28, "golf_wots_28_spend.json", (464, 79, 598, 481)),
            (wots.FULL_SUM_27, "golf_wots_27_spend.json", (448, 79, 582, 470)),
        ]
        for profile, filename, expected in profiles:
            with self.subTest(lanes=profile.lanes):
                vector = load_vector(filename)
                self.assertEqual(bytes.fromhex(vector["sibling_hex"]), self.sibling)
                result = wots.replay(vector, profile)
                fields = ("signature_bytes", "program_bytes", "witness_bytes", "work")
                self.assertEqual(tuple(result[field] for field in fields), expected)
                digest = bytes.fromhex(vector["sighash_hex"])
                randomizer = bytes.fromhex(vector["signature_hex"])[:16]
                challenge = sha256(digest + randomizer).digest()[:16].hex()
                digits = [int(nibble, 16) for nibble in challenge]
                self.assertEqual(sum(digits), profile.digit_sum)
                self.assertEqual(sum(digits[profile.lanes:]), 0)
                self.assertEqual(wots._digits(profile, digest, randomizer, signing=True),
                                 digits[:profile.lanes])

                seed = bytes.fromhex(vector["public_seed_hex"])
                commitment = bytes.fromhex(vector["commitment_hex"])
                damaged = bytearray.fromhex(vector["signature_hex"])
                damaged[-1] ^= 1
                self.assertFalse(wots.verify(seed, commitment, digest, damaged, profile))
                code = bytes.fromhex(vector["program_hex"])
                tx = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION, sibling_hash=self.sibling)
                with self.assertRaisesRegex(ScriptFailure, "equality"):
                    execute_register(code, pack_stream(seed + damaged), tx.control_block,
                                     sighash_context=tx.context)

    def test_full_sum_nonzero_suffix_fits_without_padding(self):
        profile = wots.FULL_SUM_28
        for label, annex, counter, tail_sum in ((b"bare", None, 10368, 42),
                                                (b"funded", b"\x50" + bytes(120), 13677, 23)):
            with self.subTest(label=label):
                # These disposable keys sign separate transactions with their own annex.
                seed = sha256(b"golf test seed " + label).digest()[:16]
                starts = [sha256(b"golf test private " + label + bytes([i])).digest()[:16]
                          for i in range(28)]
                ends = [chain(seed, i, x, 0, 15) for i, x in enumerate(starts)]
                commitment = sha256(seed + bytes.fromhex("0120") + b"".join(ends)).digest()
                code = wots.program(commitment, profile)
                tx = make_p2mr_transaction(code, annex, leaf_version=STACK_LEAF_VERSION,
                                           sibling_hash=self.sibling)
                digest = tx.context.digest(code, 0xffffffff)
                randomizer = counter.to_bytes(16, "big")
                challenge = sha256(digest + randomizer).digest()[:16].hex()
                digits = [int(nibble, 16) for nibble in challenge]
                self.assertEqual((sum(digits), sum(digits[28:])), (288, tail_sum))
                self.assertIsNone(wots._digits(profile, digest, randomizer, signing=True))

                states = [chain(seed, i, x, 0, d) for i, (x, d) in enumerate(zip(starts, digits))]
                signature = randomizer + b"".join(states)
                self.assertTrue(wots.verify(seed, commitment, digest, signature, profile))
                args = pack_stream(seed + signature)
                result = execute_register(code, args, tx.control_block,
                                          sighash_context=tx.context, annex=annex)
                self.assertEqual(result.budget_spent, 481 + tail_sum)


if __name__ == "__main__":
    unittest.main()
