"""Signed spends for the compact, parameterized SHA2-128s Script."""

from dataclasses import replace
from hashlib import sha256
import unittest

from compact_fips205 import compile_verifier, initial_stack
from fips205_adapter import generate_keypair, has_slh_dsa, sign, verify
from fips205_reference import trace_verify
from fips205_spend import make_p2mr_transaction, verify_p2mr_commitment
from fixtures import load_vector
from script_vm import ScriptFailure, execute_compressed, serialize_witness


class CompactFipsSpendTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.vector = load_vector("studies/compact_fips205_spend.json")
        cls.public_key = bytes.fromhex(cls.vector["public_key_hex"])
        cls.signature = b"".join(map(bytes.fromhex, cls.vector["signature_parts_hex"]))
        cls.compiled = compile_verifier(cls.public_key)
        cls.script = cls.compiled.encoded_script
        cls.annex = bytes.fromhex(cls.vector["annex_hex"]) or None
        cls.tx = make_p2mr_transaction(cls.script, cls.annex)
        cls.message = cls.tx.context.digest(cls.script, 0xffffffff)
        cls.trace = trace_verify(cls.public_key, cls.message, cls.signature)
        cls.stack = initial_stack(cls.trace, cls.public_key)

    def execute(self, stack, context=None):
        return execute_compressed(
            self.script, stack, self.tx.control_block, annex=self.annex,
            sighash_context=self.tx.context if context is None else context,
        )

    def test_signed_vector_and_resource_use(self):
        self.assertTrue(self.trace.valid)
        self.assertEqual(self.message.hex(), self.vector["sighash_hex"])
        self.assertTrue(verify_p2mr_commitment(
            self.script, self.tx.control_block, self.tx.output_program,
        ))
        self.assertEqual(self.tx.output_program.hex(), self.vector["output_program_hex"])
        self.assertEqual(self.script.hex(), self.vector["encoded_script_hex"])
        result = self.execute(self.stack)
        self.assertEqual(result.stack, (b"\x01",))
        self.assertFalse(result.success_by_op_success)

        items = [*self.stack, self.script, self.tx.control_block]
        if self.annex is not None:
            items.append(self.annex)
        witness = serialize_witness(items)
        self.assertEqual(sha256(witness).hexdigest(), self.vector["witness_sha256_hex"])
        actual = {
            "encoded_script_bytes": len(self.script),
            "expanded_script_bytes": len(self.compiled.expanded_script),
            "physical_witness_bytes": len(witness),
            "initial_stack_items": len(self.stack),
            "peak_stack_items": result.peak_stack_elements,
            "decoded_positions": result.decoded_positions,
            "illustrative_work_units": result.budget_spent,
            "fips_hash_calls": self.trace.hash_calls,
            "fips_sha256_compressions": self.trace.sha256_blocks,
            "wots_rounds": self.trace.wots_rounds,
        }
        self.assertEqual(actual, self.vector["measurements"])
        self.assertLessEqual(len(self.compiled.expanded_script) - len(self.script), len(witness))
        self.assertLessEqual(result.decoded_positions, len(witness))
        self.assertLessEqual(result.peak_stack_elements, 1000)
        self.assertGreaterEqual(result.budget_remaining, 0)

    def test_mutated_signature_fails_with_rederived_hints(self):
        # R, FORS secret and authentication path, WOTS chain, XMSS path.
        for part in (0, 1, 2, 183, 490):
            with self.subTest(part=part):
                damaged = bytearray(self.signature)
                damaged[16 * part] ^= 1
                trace = trace_verify(self.public_key, self.message, bytes(damaged))
                self.assertFalse(trace.valid)
                with self.assertRaises(ScriptFailure):
                    self.execute(initial_stack(trace, self.public_key))

    def test_signature_binds_transaction(self):
        changed = replace(self.tx.context, lock_time=1)
        wrong_message = changed.digest(self.script, 0xffffffff)
        trace = trace_verify(self.public_key, wrong_message, self.signature)
        self.assertFalse(trace.valid)
        with self.assertRaises(ScriptFailure):
            self.execute(initial_stack(trace, self.public_key), changed)

    def test_signature_parts_have_fixed_width(self):
        for part in (0, 1, 2, 183, 490):
            index = self.stack.index(self.trace.signature_parts[part])
            for size in (15, 17):
                with self.subTest(part=part, size=size):
                    items = list(self.stack)
                    items[index] = (items[index] + b"\x00")[:size]
                    with self.assertRaises(ScriptFailure):
                        self.execute(items)

    def test_auxiliary_items_are_authenticated(self):
        for i, name in enumerate(self.compiled.initial_names):
            if name.startswith("sig_"):
                continue
            with self.subTest(item=name):
                items = list(self.stack)
                items[i] = bytes([items[i][0] ^ 1]) + items[i][1:]
                with self.assertRaises(ScriptFailure):
                    self.execute(items)

    def test_new_openssl_signature_authorizes_new_transaction(self):
        if not has_slh_dsa():
            self.skipTest("OpenSSL with SLH-DSA-SHA2-128s is required")
        self.assertTrue(verify(self.public_key, self.message, self.signature))

        private_key, public_key = generate_keypair()
        script = compile_verifier(public_key).encoded_script
        # Fund the maximum 3,570 WOTS+ rounds for this fresh signature.
        # The fixed vector separately measures its actual physical witness.
        annex = b"\x50" + bytes(16_383)
        tx = make_p2mr_transaction(script, annex)
        context = replace(tx.context, lock_time=1)
        message = context.digest(script, 0xffffffff)
        signature = sign(private_key, message)
        trace = trace_verify(public_key, message, signature)
        self.assertTrue(trace.valid)
        result = execute_compressed(
            script, initial_stack(trace, public_key), tx.control_block,
            annex=annex, sighash_context=context,
        )
        self.assertEqual(result.stack, (b"\x01",))
        changed_annex = annex[:-1] + b"\x01"
        changed_context = replace(context, annex=changed_annex)
        changed_message = changed_context.digest(script, 0xffffffff)
        changed_trace = trace_verify(public_key, changed_message, signature)
        self.assertFalse(changed_trace.valid)
        with self.assertRaises(ScriptFailure):
            execute_compressed(
                script, initial_stack(changed_trace, public_key), tx.control_block,
                annex=changed_annex, sighash_context=changed_context,
            )


if __name__ == "__main__":
    unittest.main()
