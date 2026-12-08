"""Replay the full stack experiments and check what each signed input binds."""

from dataclasses import replace
import unittest

from compare_hybrid import PROFILES, replay
from fips205_reference import trace_verify
from fips205_spend import make_p2mr_transaction
from fixtures import load_vector
from script_vm import ScriptFailure, execute_compressed


class HybridSpendTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        vector = load_vector("studies/hybrid_fips205_spends.json")
        cls.public_key = bytes.fromhex(vector["public_key_hex"])
        cls.spends = vector["spends"]

    def test_signed_profiles(self):
        self.assertEqual(PROFILES.keys(), self.spends.keys())
        for name, spend in self.spends.items():
            with self.subTest(profile=name):
                measured = replay(name, self.public_key, spend)
                self.assertEqual(measured, spend["measurements"])
                self.assertLessEqual(measured["work_units"], 50 + measured["witness_bytes"])
                self.assertLessEqual(measured["max_work_units"], 50 + measured["worst_funded_witness_bytes"])

    def test_signature_root_and_transaction_binding(self):
        for name, profile in PROFILES.items():
            with self.subTest(profile=name):
                script = profile.compiler(self.public_key).encoded_script
                spend = self.spends[name]
                signature = bytes.fromhex(spend["signature_hex"])
                length = spend["annex_bytes"]
                annex = b"\x50" + bytes(length - 1) if length else None
                tx = make_p2mr_transaction(script, annex, leaf_version=profile.version)
                message = tx.context.digest(script, 0xffffffff)
                trace = trace_verify(self.public_key, message, signature)
                self.assertTrue(trace.valid)

                # The final XMSS sibling is used after all WOTS+ work. Rebuild
                # every hint so stale hints or extra work cannot cause rejection.
                mutation = signature[:-1] + bytes([signature[-1] ^ 1])
                bad = trace_verify(self.public_key, message, mutation)
                self.assertFalse(bad.valid)
                self.assertEqual(bad.wots_rounds, trace.wots_rounds)
                with self.assertRaisesRegex(ScriptFailure, "^EQUALVERIFY failed$"):
                    execute_compressed(
                        script, profile.arguments(bad, self.public_key), tx.control_block,
                        annex=annex, sighash_context=tx.context,
                    )

                # Reusing every original witness byte under another transaction
                # changes H_msg. The mismatch is checked before the FORS paths.
                changed_tx = replace(tx.context, lock_time=tx.context.lock_time + 1)
                with self.assertRaisesRegex(ScriptFailure, "^EQUALVERIFY failed$"):
                    execute_compressed(
                        script, profile.arguments(trace, self.public_key), tx.control_block,
                        annex=annex, sighash_context=changed_tx,
                    )


if __name__ == "__main__":
    unittest.main()
