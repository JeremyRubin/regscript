"""Check two real signatures, their leaf proofs, and the binding to one output."""

from pathlib import Path
import unittest

import compact_wots as wots
from fixtures import load_vector
from p2mr_hybrid_signatures import branch_transaction, replay, tapleaf
from register_fips205 import deque_verifier
from script_vm import ScriptFailure


class HybridSignatureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.vector = load_vector("p2mr_hybrid_deque_spend.json")

    def test_real_spends_share_one_scriptpubkey(self):
        report = replay(self.vector)
        self.assertEqual(report["one_time"], dict(program_bytes=90, signature_bytes=432,
                                                  annex_bytes=0, witness_bytes=577, work=646))
        self.assertEqual(report["stateless"]["program_bytes"], 182)
        self.assertEqual(report["stateless"]["annex_bytes"], 0)
        self.assertEqual(report["stateless"]["witness_bytes"], 8205)
        draft = (Path(__file__).resolve().parents[1] / "p2mr-hybrid-signatures.md").read_text()
        self.assertIn(self.vector["script_pubkey_hex"], draft)

    def test_proofs_and_sighashes_are_branch_specific(self):
        f = deque_verifier(bytes.fromhex(self.vector["fips_public_key_hex"]))
        w = wots.deque_verifier(wots.P2MR_PROFILE, bytes.fromhex(self.vector["wots_commitment_hex"]))
        # Equal annexes isolate the signing-message change due to the selected leaf.
        tx_f = branch_transaction(f, w, None)
        tx_w = branch_transaction(w, f, None)
        self.assertEqual(tx_f.context.input_outpoint, tx_w.context.input_outpoint)
        self.assertEqual(tx_f.context.input_scriptpubkey, tx_w.context.input_scriptpubkey)
        self.assertEqual(tx_f.control_block[1:], tapleaf(w))
        self.assertEqual(tx_w.control_block[1:], tapleaf(f))
        self.assertNotEqual(tx_f.context.digest(f, 0xffffffff), tx_w.context.digest(w, 0xffffffff))
        with self.assertRaisesRegex(ScriptFailure, "commitment mismatch"):
            tx_f.context.authenticate_leaf(f, tx_w.control_block)

if __name__ == "__main__":
    unittest.main()
