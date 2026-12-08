"""End-to-end FIPS 205 authorization with the composable Script verifier."""

from dataclasses import replace
from hashlib import sha256
import unittest

from composable_fips205 import compile_verifier, initial_stack
from fips205_adapter import generate_keypair, has_slh_dsa, sign, verify
from fips205_reference import trace_verify
from fips205_spend import make_p2mr_transaction, verify_p2mr_commitment
from fixtures import load_vector
from script_vm import (
    ScriptFailure, execute_compressed, serialize_witness, witness_size,
)


class FixedComposableFips205VectorTests(unittest.TestCase):
    def test_saved_full_spend_vector(self) -> None:
        vector = load_vector("studies/fips205_composable_spend.json")
        public_key = bytes.fromhex(vector["public_key_hex"])
        signature = b"".join(bytes.fromhex(part) for part in (
            vector["signature_parts_hex"]
        ))
        compiled = compile_verifier(public_key)
        transaction = make_p2mr_transaction(compiled.encoded_script)
        message = transaction.context.digest(
            compiled.encoded_script, 0xFFFFFFFF
        )
        trace = trace_verify(public_key, message, signature)
        stack = initial_stack(trace, public_key)
        witness = serialize_witness([
            *stack, compiled.encoded_script, transaction.control_block,
        ])
        result = execute_compressed(
            compiled.encoded_script, stack, transaction.control_block,
            sighash_context=transaction.context,
        )
        self.assertTrue(trace.valid)
        if has_slh_dsa():
            self.assertTrue(verify(public_key, message, signature))
        self.assertEqual(result.stack, (b"\x01",))
        self.assertTrue(verify_p2mr_commitment(
            compiled.encoded_script, transaction.control_block,
            transaction.output_program,
        ))
        self.assertEqual(message.hex(), vector["sighash_hex"])
        self.assertEqual(
            transaction.control_block.hex(), vector["control_block_hex"]
        )
        self.assertEqual(
            transaction.output_program.hex(), vector["output_program_hex"]
        )
        self.assertEqual(
            sha256(compiled.encoded_script).hexdigest(),
            vector["encoded_script_sha256_hex"],
        )
        self.assertEqual(
            sha256(witness).hexdigest(),
            vector["serialized_witness_sha256_hex"],
        )
        for actual, key in (
            (len(compiled.encoded_script), "encoded_script_bytes"),
            (len(compiled.expanded_script), "expanded_script_bytes"),
            (len(witness), "serialized_witness_bytes"),
            (len(stack), "initial_stack_items"),
            (result.decoded_positions, "decoded_positions"),
            (result.peak_stack_elements, "peak_stack_elements"),
            (result.budget_spent, "illustrative_work_spent"),
            (trace.hash_calls, "fips_hash_calls"),
            (trace.sha256_blocks, "fips_sha256_blocks"),
            (trace.wots_rounds, "fips_wots_rounds"),
        ):
            self.assertEqual(actual, vector[key], key)


class ComposableFips205SpendTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        if not has_slh_dsa():
            raise unittest.SkipTest("OpenSSL with SLH-DSA-SHA2-128s is required")

        cls.private_key, cls.public_key = generate_keypair()
        cls.compiled = compile_verifier(cls.public_key)
        cls.transaction = make_p2mr_transaction(cls.compiled.encoded_script)
        cls.message = cls.transaction.context.digest(
            cls.compiled.encoded_script, 0xFFFFFFFF
        )
        cls.signature = sign(cls.private_key, cls.message)
        cls.trace = trace_verify(cls.public_key, cls.message, cls.signature)
        cls.stack = initial_stack(cls.trace, cls.public_key)

    def execute(self, stack=None, context=None):
        return execute_compressed(
            self.compiled.encoded_script,
            self.stack if stack is None else stack,
            self.transaction.control_block,
            sighash_context=self.transaction.context if context is None else context,
        )

    def changed_item(self, name: str, *, length_change: int = 0):
        items = list(self.stack)
        index = self.compiled.initial_names.index(name)
        item = items[index]
        if length_change == -1:
            items[index] = item[:-1]
        elif length_change == 1:
            items[index] = item + b"\x00"
        else:
            items[index] = bytes([item[0] ^ 1]) + item[1:]
        return tuple(items)

    def test_standard_signature_authorizes_full_p2mr_spend(self) -> None:
        self.assertTrue(verify(self.public_key, self.message, self.signature))
        self.assertTrue(self.trace.valid)
        self.assertTrue(verify_p2mr_commitment(
            self.compiled.encoded_script,
            self.transaction.control_block,
            self.transaction.output_program,
        ))
        result = self.execute()
        self.assertEqual(result.stack, (b"\x01",))
        self.assertEqual(result.hash_calls, self.trace.hash_calls + 4)
        self.assertLessEqual(result.peak_stack_elements, 1000)
        physical = witness_size([
            *self.stack, self.compiled.encoded_script,
            self.transaction.control_block,
        ])
        self.assertLess(physical, 400_000)
        self.assertLessEqual(result.decoded_positions, physical)
        self.assertLessEqual(
            len(self.compiled.expanded_script) - len(self.compiled.encoded_script),
            physical,
        )
        self.assertGreaterEqual(result.budget_remaining, 0)

    def test_signature_and_address_mutations_fail(self) -> None:
        for name in (
            "sig_0", "sig_1", "sig_183", "sig_490",
            "seed_hint", "zero48_hint", "tree_0", "keypair_0",
            "checksum_0",
            "fors_idx_0_0", "fors_idx_13_12",
            "xmss_idx_0_1", "xmss_idx_6_9",
        ):
            with self.subTest(name=name), self.assertRaises(ScriptFailure):
                self.execute(self.changed_item(name))

    def test_noncanonical_witness_item_lengths_fail(self) -> None:
        for name in (
            "sig_1", "seed_hint", "zero48_hint", "tree_0",
            "keypair_0", "checksum_0", "fors_idx_0_0",
            "xmss_idx_0_1",
        ):
            for length_change in (-1, 1):
                with self.subTest(name=name, length_change=length_change):
                    with self.assertRaises(ScriptFailure):
                        self.execute(self.changed_item(
                            name, length_change=length_change,
                        ))

    def test_mutated_signature_with_recomputed_hints_fails(self) -> None:
        for part in (0, 1, 183, 490):
            with self.subTest(part=part):
                signature = bytearray(self.signature)
                signature[16 * part] ^= 1
                trace = trace_verify(
                    self.public_key, self.message, bytes(signature)
                )
                self.assertFalse(trace.valid)
                with self.assertRaises(ScriptFailure):
                    self.execute(initial_stack(trace, self.public_key))

    def test_transaction_digest_is_bound_and_not_hardcoded(self) -> None:
        changed_context = replace(self.transaction.context, lock_time=1)
        with self.assertRaises(ScriptFailure):
            self.execute(context=changed_context)

        changed_message = changed_context.digest(
            self.compiled.encoded_script, 0xFFFFFFFF
        )
        changed_signature = sign(self.private_key, changed_message)
        changed_trace = trace_verify(
            self.public_key, changed_message, changed_signature
        )
        self.assertTrue(changed_trace.valid)
        result = self.execute(
            initial_stack(changed_trace, self.public_key), changed_context
        )
        self.assertEqual(result.stack, (b"\x01",))


if __name__ == "__main__":
    unittest.main()
