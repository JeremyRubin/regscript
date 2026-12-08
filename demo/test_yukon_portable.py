"""P2MR acceptance and rejection for the published constant-sum hypertree."""

from dataclasses import replace
import unittest

from fips205_spend import SIBLING_HASH, make_p2mr_transaction
from fixtures import load_vector
from register_vm import STACK_LEAF_VERSION, execute_register
from script_vm import ScriptFailure
from witness_stream import pack_stream
import yukon_portable as scheme


class PortableYukonTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.vector = load_vector(scheme.VECTOR)
        cls.code = scheme.program(bytes.fromhex(cls.vector["commitment_hex"]))
        cls.tx = make_p2mr_transaction(cls.code, leaf_version=STACK_LEAF_VERSION, sibling_hash=SIBLING_HASH)
        cls.stream = bytes.fromhex(cls.vector["public_seed_hex"] + cls.vector["signature_hex"])

    def test_serialized_spend(self):
        result = scheme.replay(self.vector)
        self.assertEqual(result, {key: self.vector[key] for key in result})
        self.assertEqual(len(self.tx.control_block), 33)
        self.assertGreaterEqual(result["measurements"]["remaining_work"], 0)

    def test_transaction_and_witness_binding(self):
        def run(stream, context):
            execute_register(self.code, pack_stream(stream), self.tx.control_block, sighash_context=context)

        changed = replace(self.tx.context, sha_outputs=bytes(32))
        with self.assertRaises(ScriptFailure):
            run(self.stream, changed)
        # Public seed, FORS secret, first WOTS counter, final XMSS sibling.
        for offset in (0, 32, 32 + 10 * 14 * 16, len(self.stream) - 1):
            with self.subTest(offset=offset):
                changed_stream = bytearray(self.stream)
                changed_stream[offset] ^= 1
                with self.assertRaises(ScriptFailure):
                    run(bytes(changed_stream), self.tx.context)
        with self.assertRaises(ScriptFailure):
            run(self.stream[:-1], self.tx.context)


if __name__ == "__main__":
    unittest.main()
