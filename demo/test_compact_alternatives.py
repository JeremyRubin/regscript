"""Exercise the primitive tradeoffs on separately signed P2MR leaves."""

import unittest

from compare_fips205 import compare_variants
from compact_fips205_hints import compile_verifier, hint_names, initial_stack
from fips205_adapter import generate_keypair, has_slh_dsa, sign, verify
from fips205_reference import trace_verify
from fips205_spend import make_p2mr_transaction, verify_p2mr_commitment
from fixtures import load_vector
from replay_fips205 import replay_compact
from script_vm import ScriptFailure, execute_compressed


class FixedTwoPrimitiveSpendTest(unittest.TestCase):
    def test_no_annex_spend(self):
        vector = load_vector("studies/compact_fips205_hints_spend.json")
        actual = replay_compact(vector)
        self.assertEqual(actual["program_bytes"], vector["encoded_bytes"])
        self.assertEqual(actual["expanded_script_bytes"], vector["expanded_bytes"])
        self.assertEqual(actual["witness_bytes"], vector["witness_bytes"])
        self.assertEqual(actual["illustrative_work_units"], vector["work"])
        self.assertEqual(actual["wots_rounds"], vector["rounds"])


class AlternativeFipsSpendTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not has_slh_dsa():
            raise unittest.SkipTest("OpenSSL with SLH-DSA-SHA2-128s is required")
        cls.private_key, cls.public_key = generate_keypair()

    def test_compiled_primitives_in_signed_variants(self):
        results = compare_variants(self.private_key, self.public_key)
        expected = {
            "baseline_only": set(),
            "scalar_chain_only": {"SHA256V_CHAIN"},
            "scalar_chain_path": {"SHA256V_CHAIN", "SHA256V_PATH"},
            "scalar_chain_path_bitslice": {"BITSLICE", "SHA256V_CHAIN", "SHA256V_PATH"},
            "indexed": {"BITSLICE", "SHA256V_CHAINS", "SHA256V_PATH"},
            "indexed_hints": {"SHA256V_CHAINS", "SHA256V_PATH"},
            "chains_only": {"SHA256V_CHAINS"},
            "inline_paths": {"BITSLICE", "SHA256V_CHAINS"},
            "inline_chains": {"BITSLICE", "SHA256V_PATH"},
            "inline_both": {"BITSLICE"},
        }
        self.assertEqual(results.keys(), expected.keys())
        for name, primitives in expected.items():
            with self.subTest(compiler=name):
                self.assertTrue(results[name]["cleanstack"])
                self.assertEqual(set(results[name]["primitives"]), primitives)

    def test_supplied_fields_match_authenticated_bits(self):
        compiled = compile_verifier(self.public_key)
        script = compiled.encoded_script
        annex = b"\x50" + bytes(16_383)
        tx = make_p2mr_transaction(script, annex)
        self.assertTrue(verify_p2mr_commitment(script, tx.control_block, tx.output_program))
        message = tx.context.digest(script, 0xffffffff)
        signature = sign(self.private_key, message)
        self.assertTrue(verify(self.public_key, message, signature))
        trace = trace_verify(self.public_key, message, signature)
        self.assertTrue(trace.valid)
        stack = initial_stack(trace, self.public_key)

        def execute(items):
            return execute_compressed(script, items, tx.control_block, annex=annex,
                                      sighash_context=tx.context)

        self.assertEqual(execute(stack).stack, (b"\x01",))
        for name in hint_names():
            idx = compiled.initial_names.index(name)
            for bad in (stack[idx][:-1], stack[idx][:-1] + bytes([stack[idx][-1] ^ 1])):
                with self.subTest(hint=name, size=len(bad)):
                    changed = list(stack)
                    changed[idx] = bad
                    with self.assertRaises(ScriptFailure):
                        execute(changed)


if __name__ == "__main__":
    unittest.main()
