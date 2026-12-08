import unittest

import compact_fips205_hints as selected
from fips205_adapter import generate_keypair, has_slh_dsa, sign
from fips205_reference import trace_verify
from fips205_spend import make_p2mr_transaction
from scalar_lane_layouts import address_hint_stack, checked_address_chain
from script_vm import ScriptFailure, execute_compressed


class ScalarAddressTest(unittest.TestCase):
    def test_all_packed_wots_addresses_are_authenticated(self):
        if not has_slh_dsa():
            self.skipTest("OpenSSL with SLH-DSA-SHA2-128s is required")
        private, key = generate_keypair()
        script = selected.compile_verifier(key, chain_body=checked_address_chain).encoded_script
        annex = b"\x50" + bytes(16_383)
        tx = make_p2mr_transaction(script, annex)
        digest = tx.context.digest(script, 0xffffffff)
        trace = trace_verify(key, digest, sign(private, digest))
        self.assertTrue(trace.valid)
        stack = address_hint_stack(trace, key)
        original = execute_compressed(script, stack, tx.control_block, annex=annex, sighash_context=tx.context)
        self.assertEqual(original.stack, (b"\x01",))
        hints = [i for i, field in enumerate(stack) if len(field) == 14]
        self.assertEqual(len(hints), 7)
        for layer, index in enumerate(hints):
            with self.subTest(layer=layer):
                changed = list(stack)
                changed[index] = bytes([layer ^ 1]) + stack[index][1:]
                with self.assertRaisesRegex(ScriptFailure, "^EQUALVERIFY failed$"):
                    execute_compressed(script, changed, tx.control_block, annex=annex,
                                       sighash_context=tx.context)
