import unittest

from fips205_spend import make_p2mr_transaction
from reg_scalar_trial import replay_funded
from register_fips205 import byte, emit, static_repeat
from register_vm import Op, PAGE_PRICED_LEAF_VERSION, SCALAR_LEAF_VERSION, execute_register
from script_vm import ScriptFailure


class ScalarRegisterSpendTests(unittest.TestCase):
    def run_leaf(self, code, version=SCALAR_LEAF_VERSION):
        tx = make_p2mr_transaction(code, leaf_version=version)
        return execute_register(code, (), tx.control_block, research=True, sighash_context=tx.context)

    def test_seven_layers_of_scalar_chains(self):
        result = replay_funded()
        self.assertEqual(result["program_bytes"], 215)
        self.assertEqual(result["dispatches"], 1131)
        self.assertEqual(result["witness_bytes"], 16374)
        self.assertEqual(result["work"] - 3 * result["rounds"], 5714)
        self.assertEqual(result["remaining"], 3 * (3570 - result["rounds"]))

    def test_scalar_leaf_has_no_batched_chain_fallback(self):
        with self.assertRaisesRegex(ScriptFailure, "batched chains unavailable"):
            self.run_leaf(emit(Op.CHAINS, 0))
        for op in (Op.CHAIN, Op.COLLECT):
            with self.assertRaisesRegex(ScriptFailure, "unknown register instruction"):
                self.run_leaf(emit(op, 0), version=PAGE_PRICED_LEAF_VERSION)

    def test_collection_requires_one_element_per_bounded_iteration(self):
        append = emit(Op.COLLECT, 0, byte(3))
        with self.assertRaisesRegex(ScriptFailure, "loop ordinal"):
            self.run_leaf(append)
        with self.assertRaisesRegex(ScriptFailure, "length differs"):
            self.run_leaf(static_repeat(2, append, emit(Op.JOIN, 0, 0)))
