"""Replay compact register programs authorizing actual signed P2MR spends."""

from dataclasses import replace
import unittest

from fips205_adapter import generate_keypair, has_slh_dsa, sign, verify
from fips205_reference import trace_verify
from fips205_spend import make_p2mr_transaction
from fixtures import load_vector
from register_fips205 import LEAF_VERSION, emit, initial_stack, program, static_repeat
from register_vm import Op, execute_register
from replay_fips205 import replay_register
from script_vm import serialize_witness


class RegisterBoundaryTests(unittest.TestCase):
    @staticmethod
    def execute(code, items=()):
        tx = make_p2mr_transaction(code, leaf_version=LEAF_VERSION)
        return execute_register(code, items, tx.control_block, research=True, sighash_context=tx.context)

    def test_bounded_repeat_counts_every_iteration(self):
        initialize = emit(Op.JOIN, 0, 1, 16)
        equality = emit(Op.VERIFY_EQUAL, 0, 16)
        self.execute(initialize + static_repeat(2, equality))
        with self.assertRaisesRegex(ValueError, "budget"):
            self.execute(initialize + static_repeat(255, equality))

    def test_registers_start_empty(self):
        self.execute(emit(Op.VERIFY_EQUAL, 0, 255, 0))
        with self.assertRaisesRegex(ValueError, "equality"):
            self.execute(emit(Op.VERIFY_EQUAL, 0, 255, 1, 0))

    def test_rejects_invalid_operands(self):
        malformed = (
            (emit(Op.HASH, 0, 16, 2, 16), ()),  # truncated source list
            (emit(Op.JOIN, 0, 1, 48), ()),  # loop ordinal outside a repeat
            (emit(Op.JOIN, 0, 1, 49), ()),  # undefined operand selector
            (emit(Op.READ, 0, 200) + emit(Op.JOIN, 1, 3, 0, 0, 0), (bytes(200),)),
        )
        for code, items in malformed:
            with self.subTest(code=code.hex()), self.assertRaises(ValueError):
                self.execute(code, items)


class RegisterFipsSpendTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.vector = load_vector("studies/register_fips205_spend.json")
        cls.pk = bytes.fromhex(cls.vector["public_key_hex"])
        cls.sig = b"".join(map(bytes.fromhex, cls.vector["signature_parts_hex"]))
        cls.code = program(cls.pk)
        cls.stack = initial_stack(cls.sig, cls.pk)
        cls.tx = make_p2mr_transaction(cls.code, leaf_version=LEAF_VERSION)
        cls.message = cls.tx.context.digest(cls.code, 0xffffffff)

    def execute(self, stack, context=None):
        return execute_register(
            self.code, stack, self.tx.control_block,
            research=True, sighash_context=self.tx.context if context is None else context,
        )

    def test_fixed_spend(self):
        self.assertEqual(replay_register(self.vector), self.vector["measurements"])

    def test_mutated_fields_and_signature(self):
        for item in (0, 1, 2, 3, 184, 491):
            with self.subTest(item=item):
                args = list(self.stack)
                args[item] = bytes([args[item][0] ^ 1]) + args[item][1:]
                if item:
                    self.assertFalse(trace_verify(self.pk, self.message, b"".join(args[1:])).valid)
                with self.assertRaises(ValueError):
                    self.execute(args)

    def test_witness_shape(self):
        for idx in (0, 1, 2, 3, 184, 491):
            for new in (self.stack[idx][:-1], self.stack[idx] + b"\x00"):
                with self.subTest(item=idx, length=len(new)):
                    args = list(self.stack)
                    args[idx] = new
                    with self.assertRaises(ValueError):
                        self.execute(args)
        for args in (self.stack[:-1], (*self.stack, b"")):
            with self.assertRaises(ValueError):
                self.execute(args)

    def test_different_transaction_rejects_signature(self):
        context = replace(self.tx.context, lock_time=1)
        with self.assertRaises(ValueError):
            self.execute(self.stack, context)

    def test_sibling_is_bound_to_spent_output(self):
        control = self.tx.control_block
        other = control[:-1] + bytes([control[-1] ^ 1])
        with self.assertRaisesRegex(ValueError, "commitment"):
            execute_register(self.code, self.stack, other, research=True, sighash_context=self.tx.context)

    def test_openssl_signs_fresh_transaction_with_annex(self):
        if not has_slh_dsa():
            self.skipTest("OpenSSL with SLH-DSA-SHA2-128s is required")
        self.assertTrue(verify(self.pk, self.message, self.sig))

        private, pk = generate_keypair()
        code = program(pk)
        # Every additional executed chain round costs three units. Fund
        # the 3,570-round bound before signing the annex commitment.
        measured = self.vector["measurements"]
        maximum_work = measured["illustrative_work_units"] + 3 * (3570 - measured["wots_rounds"])
        required_extra = maximum_work - 50 - measured["witness_bytes"]
        annex = b"\x50" + bytes(required_extra - 4)  # marker and 3-byte length
        tx = make_p2mr_transaction(code, annex, leaf_version=LEAF_VERSION)
        message = tx.context.digest(code, 0xffffffff)
        sig = sign(private, message)
        self.assertTrue(trace_verify(pk, message, sig).valid)
        stack = initial_stack(sig, pk)
        witness = serialize_witness([*stack, code, tx.control_block, annex])
        self.assertEqual(len(witness) + 50, maximum_work)
        execute_register(code, stack, tx.control_block, research=True, sighash_context=tx.context, annex=annex)
        other = annex[:-1] + b"\x01"
        with self.assertRaises(ValueError):
            execute_register(code, stack, tx.control_block,
                             research=True, sighash_context=replace(tx.context, annex=other), annex=other)


if __name__ == "__main__":
    unittest.main()
