"""Signed P2MR spends using a numbered curve and the same explicit domain."""

from dataclasses import replace
import json
import unittest

from curves.curve_registry import REGISTRY
from curves.fixture_signer import bip340
from register_vm import DEQUE_LEAF_VERSION, register_work_budget, execute_register
from script_vm import ScriptFailure
from curves.run import HERE, compile_program, deque_receipt, deque_spend, inputs, make_spend, measure


class NamedSpendTests(unittest.TestCase):
    def test_named_and_explicit_spends(self):
        named = json.loads((HERE / "named_receipts.json").read_text())
        custom = json.loads((HERE / "receipts.json").read_text())
        for profile, record in named.items():
            with self.subTest(profile=profile):
                self.assertEqual(measure(profile, record), record)
                self.assertEqual(record["work"] + record["remaining_work"],
                                 register_work_budget(record["witness_bytes"]))
        pairs = (
            ("named-secp256k1", named["explicit-secp256k1"], 0),
            ("named-p521", custom["p521"], 1),
        )
        for name, explicit, curve_id in pairs:
            record = named[name]
            with self.subTest(profile=name):
                self.assertEqual(record["load_work"], 1)
                self.assertLess(record["schnorr_work"], explicit["schnorr_work"])
                self.assertEqual(record["domain_sha256"], explicit["domain_sha256"])
                self.assertEqual(explicit["program_bytes"] - record["program_bytes"], len(REGISTRY[curve_id]) - 2)
                self.assertNotEqual(record["sighash"], explicit["sighash"])
                curve, public, code, _, _ = inputs(name)
                annex = b"\x50" + bytes(record["annex_bytes"] - 1) if record["annex_bytes"] else None
                with self.assertRaisesRegex(ValueError, "rejected the transaction signature"):
                    make_spend(curve, public, code, annex, bytes.fromhex(explicit["signature"]))

    def test_declared_work_counts_toward_transaction_weight(self):
        receipt = deque_receipt("default-p521")
        self.assertEqual((receipt["physical_weight"], receipt["effective_weight"]), (627, 976))

    def test_current_curve_signature_commits_to_the_deque_leaf(self):
        code, signature, tx = deque_spend("default-p521")
        self.assertEqual((tx.context.leaf_version, len(code), code[:4]), (DEQUE_LEAF_VERSION, 80, bytes.fromhex("80 fa 05 20")))
        result = execute_register(code, [signature], tx.control_block, sighash_context=tx.context, annex=tx.context.annex)
        self.assertEqual((result.budget_spent, result.budget_remaining), (3047, 1))
        old = json.loads((HERE / "named_receipts.json").read_text())["default-p521"]
        with self.assertRaisesRegex(ScriptFailure, "verification failed"):
            execute_register(code, [bytes.fromhex(old["signature"])], tx.control_block,
                             sighash_context=tx.context, annex=tx.context.annex)

    def test_funded_named_spends_and_signature_binding(self):
        records = json.loads((HERE / "named_receipts.json").read_text())
        for profile, shape in (("named-secp256k1", (51, 235, 0, 530)),
                               ("default-p521", (81, 3039, 343, 974)),
                               ("named-p521", (85, 3040, 339, 974))):
            record = records[profile]
            with self.subTest(profile=profile):
                fields = ("program_bytes", "work", "annex_bytes", "transaction_weight")
                self.assertEqual(tuple(record[field] for field in fields), shape)
                signer, public, code, _, _ = inputs(profile)
                signature = bytes.fromhex(record["signature"])
                annex_len = record["annex_bytes"]
                annex = b"\x50" + bytes(annex_len - 1) if annex_len else None
                tx, _, _, stream_items = make_spend(signer, public, code, annex, signature)
                damaged = signature[:-1] + bytes([signature[-1] ^ 1])
                changed_annex = (annex or b"\x50") + b"\x01"
                for args, spend_annex in (([damaged], annex), (stream_items, changed_annex)):
                    with self.assertRaisesRegex(ScriptFailure, "verification failed"):
                        context = replace(tx.context, annex=spend_annex)
                        execute_register(code, args, tx.control_block, sighash_context=context, annex=spend_annex)

    def test_initial_p521_omits_only_the_numbered_load(self):
        receipts = json.loads((HERE / "named_receipts.json").read_text())
        default, numbered = receipts["default-p521"], receipts["named-p521"]
        default_code = inputs("default-p521")[2]
        numbered_code = inputs("named-p521")[2]
        self.assertEqual(numbered_code, bytes.fromhex("b0 23 00 01") + default_code)
        self.assertEqual(default["load_work"], 0)
        self.assertEqual(numbered["work"] - default["work"], numbered["load_work"])

    def test_spending_key_builder_rejects_unassigned_id(self):
        with self.assertRaisesRegex(ValueError, "unassigned curve ID"):
            compile_program(2, bytes(32))
        for bad in (b"\x00\x02", REGISTRY[0][:-1], REGISTRY[0] + b"\xf0"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                compile_program(bad, bytes(32))

    def test_secp256k1_uses_bip340(self):
        record = json.loads((HERE / "named_receipts.json").read_text())["named-secp256k1"]
        message = bytes.fromhex(record["sighash"])
        public = bytes.fromhex(record["public_key"])
        sig = bytes.fromhex(record["signature"])
        self.assertEqual(len(sig), 64)
        self.assertTrue(bip340.schnorr_verify(message, public, sig))
        self.assertFalse(bip340.schnorr_verify(message, public, sig[:32] + bip340.bytes_from_int(bip340.n)))
