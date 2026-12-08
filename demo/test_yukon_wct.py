"""Independent signature recovery and P2MR execution for the compact WCT forest."""

from dataclasses import replace
from hashlib import sha256
from unittest import TestCase

from fips205_spend import make_p2mr_transaction
from fixtures import load_vector
from register_fips205 import LITERAL, emit
from register_vm import Op, STACK_LEAF_VERSION, execute_register, policy_const, stack_items
from script_vm import ScriptFailure, serialize_witness
from wct_reference import chain_end, recover_root
from witness_stream import pack_stream
import yukon_wct as wct


def recover_commitment(seed, message, signature):
    root = recover_root(seed, message, signature, layers=3, height=14, lanes=26, bits=5, digit_sum=620)
    return None if root is None else sha256(b"\x07" + seed + root).digest()


class WctSpendingTest(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = load_vector(wct.VECTOR)
        cls.seed = bytes.fromhex(cls.record["public_seed_hex"])
        cls.sig = bytes.fromhex(cls.record["signature_hex"])
        cls.key = bytes.fromhex(cls.record["commitment_hex"])
        cls.code = wct.program(cls.key)
        cls.tx = make_p2mr_transaction(cls.code, leaf_version=STACK_LEAF_VERSION,
                                       sibling_hash=wct.SIBLING, output_scriptpubkey=None)

    def test_end_to_end(self):
        tx = self.tx
        message = tx.context.digest(self.code, 0xffffffff)
        self.assertEqual(recover_commitment(self.seed, message, self.sig), self.key)
        arguments = pack_stream(self.seed + self.sig)
        result = execute_register(self.code, arguments, tx.control_block, sighash_context=tx.context)
        witness = serialize_witness([*arguments, self.code, tx.control_block])
        wire = tx.serialize(witness)
        self.assertIsNone(tx.context.annex)
        self.assertEqual(tx.serialized_output[9:], tx.context.input_scriptpubkey)
        self.assertGreaterEqual(result.budget_remaining, 0)
        self.assertLess(len(wire), 3500)
        self.assertEqual(self.record["signed_transaction_hex"], wire.hex())
        self.assertEqual(self.record["wtxid"], sha256(sha256(wire).digest()).digest()[::-1].hex())
        checked = wct.replay(self.record)
        self.assertEqual({k: self.record[k] for k in checked}, checked)

    def test_authorization_binds_witness_and_transaction(self):
        def rejected(sig, context, seed=self.seed):
            message = context.digest(self.code, 0xffffffff)
            self.assertNotEqual(recover_commitment(seed, message, sig), self.key)
            with self.assertRaises(ScriptFailure):
                execute_register(self.code, pack_stream(seed + sig), self.tx.control_block,
                                 sighash_context=context)

        # First local state, its first sibling, first upper counter, and final upper sibling.
        for pos in (16, 16 + 5 * 16, 16 + 5 * 14 * 16, len(self.sig) - 1):
            with self.subTest(byte=pos):
                damaged = bytearray(self.sig)
                damaged[pos] ^= 1
                rejected(bytes(damaged), self.tx.context)
        rejected(self.sig, self.tx.context, bytes(16))
        rejected(self.sig[:-1], self.tx.context)
        rejected(self.sig + b"\x00", self.tx.context)
        rejected(self.sig, replace(self.tx.context, sha_outputs=bytes(32)))


class WctChecksumEdges(TestCase):
    def test_digit_sum_boundaries_in_register_script(self):
        address = bytes(range(28))
        state = bytes(range(16))
        for total, digits in ((86, (21, 21, 22, 22)), (87, (21, 22, 22, 22)),
                              (118, (29, 29, 30, 30)), (119, (29, 30, 30, 30))):
            with self.subTest(total=total):
                code = (policy_const(0, bytes(digits)) + policy_const(3, address)
                        + wct.checksum_chain(digits=0, state=1, value=2, address=3))
                checksum = 118 - total
                if 0 <= checksum <= 31:
                    endpoint = chain_end(address, 4, checksum, state)
                    code += (emit(Op.JOIN, 4, 1, stack_items(1))
                             + emit(Op.VERIFY_EQUAL, 4, LITERAL, 16) + endpoint)
                tx = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION)
                if 0 <= checksum <= 31:
                    result = execute_register(code, (state,), tx.control_block, sighash_context=tx.context)
                    self.assertEqual(sum(31 - d for d in digits) + result.hash_calls, 37)
                else:
                    with self.assertRaisesRegex(ScriptFailure, "round count"):
                        execute_register(code, (state,), tx.control_block, sighash_context=tx.context)
