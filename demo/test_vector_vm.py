from hashlib import sha256
import unittest

from compare_vectorization import replay, vectorized_wots
import compact_fips205_hints as selected
from fips205_reference import trace_verify
from fips205_spend import LEAF_VERSION, make_p2mr_transaction
from fixtures import load_vector
from script_vm import DEMO_OPCODES, ScriptFailure, VECTORIZE, VECTOR_LEAF, encode_script, execute_compressed


class VectorScriptTests(unittest.TestCase):
    def run_leaf(self, code, args=(), version=VECTOR_LEAF):
        tx = make_p2mr_transaction(code, leaf_version=version)
        return execute_compressed(code, args, tx.control_block, sighash_context=tx.context,
                                  require_cleanstack=False)

    def test_sha256v_map_preserves_lane_order_and_counts_one_position(self):
        items = [b"left", b"right"]
        code = encode_script([2, 2, 16, 1]) + bytes([VECTORIZE, DEMO_OPCODES["SHA256V"]])
        result = self.run_leaf(code, [*items, b"tag"])
        self.assertEqual(result.decoded_positions, 5)
        self.assertEqual(result.stack, tuple(sha256(b"tag" + i.to_bytes(2, "big") + item).digest()[:16]
                                             for i, item in enumerate(items)))
        self.assertTrue(self.run_leaf(code, version=LEAF_VERSION).success_by_op_success)

    def test_instruction_boundary_and_kernel_restrictions(self):
        native = encode_script(["SHA256V_CHAINS"])
        self.assertTrue(self.run_leaf(native).success_by_op_success)
        for invalid in (bytes([VECTORIZE]), bytes([VECTORIZE, VECTORIZE]),
                        bytes([0, 0x63, VECTORIZE, 0xff, 0x68, 0x51])):
            with self.assertRaisesRegex(ScriptFailure, "vector kernel"):
                self.run_leaf(invalid)
        skipped = bytes([0, 0x63, VECTORIZE, DEMO_OPCODES["SHA256V_CHAIN"], 0x68, 0x51])
        self.assertEqual(self.run_leaf(skipped).stack, (b"\x01",))

    def test_full_signed_verification_and_mutated_signature(self):
        v = load_vector("studies/vector_stack_spend.json")
        self.assertEqual(replay(v), v["measurements"])
        key = bytes.fromhex(v["public_key_hex"])
        code = selected.compile_verifier(key, chain_body=vectorized_wots).encoded_script
        sig = bytearray.fromhex(v["signature_hex"])
        sig[-1] ^= 1
        trace = trace_verify(key, bytes.fromhex(v["sighash_hex"]), bytes(sig))
        self.assertFalse(trace.valid)
        with self.assertRaisesRegex(ScriptFailure, "EQUALVERIFY failed"):
            self.run_leaf(code, selected.initial_stack(trace, key))
