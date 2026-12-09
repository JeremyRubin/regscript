import unittest

from fips205_spend import LEAF_VERSION, make_p2mr_transaction, verify_p2mr_commitment
from script_vm import (LOCAL_GET, LOCAL_SET, LOCALS_LEAF, LOCALS_STREAM_LEAF, PAGE_PRICED_STACK_LEAF,
                       SPLIT_STREAM_LEAF, STREAM_LEAF, WREAD, ScriptFailure, execute_compressed)
from witness_stream import pack_pages


class HybridVMTests(unittest.TestCase):
    def test_single_leaf_authenticates_and_executes(self):
        program = b"\x87"  # EQUAL
        for version in (LEAF_VERSION, LOCALS_LEAF):
            with self.subTest(version=version):
                tx = make_p2mr_transaction(program, leaf_version=version, sibling_hash=None)
                control = bytes([version | 1])
                self.assertEqual(tx.output_program, tx.context.tapleaf_hash(program))
                self.assertTrue(verify_p2mr_commitment(program, control, tx.output_program,
                                                       expected_leaf_version=version))
                result = execute_compressed(program, [b"a", b"a"], control, sighash_context=tx.context)
                self.assertEqual(result.stack, (b"\x01",))
                with self.assertRaisesRegex(ScriptFailure, "one true stack item"):
                    execute_compressed(program, [b"a", b"b"], control, sighash_context=tx.context)
                with self.assertRaisesRegex(ScriptFailure, "commitment mismatch"):
                    execute_compressed(b"\x50", [], control, sighash_context=tx.context)

    def run_leaf(self, version, program, arguments=()):
        tx = make_p2mr_transaction(program, leaf_version=version)
        return execute_compressed(program, arguments, tx.control_block, sighash_context=tx.context)

    def test_local_immediates_activation_and_live_items(self):
        code = bytes([LOCAL_SET, 7, LOCAL_GET, 7, 0x87])  # SET 7, GET 7, EQUAL
        result = self.run_leaf(LOCALS_LEAF, code, [b"record", b"record"])
        self.assertEqual(result.stack, (b"\x01",))
        self.assertEqual((result.decoded_positions, result.peak_stack_elements, result.budget_spent),
                         (3, 3, 2))
        self.assertTrue(self.run_leaf(LEAF_VERSION, code).success_by_op_success)
        self.assertTrue(self.run_leaf(LOCALS_LEAF, bytes([WREAD])).success_by_op_success)
        for invalid in (bytes([LOCAL_GET]), bytes([LOCAL_GET, 9]), bytes([LOCAL_GET, 7])):
            with self.assertRaises(ScriptFailure):
                self.run_leaf(LOCALS_LEAF, invalid)
        # An occupied slot consumes a live element even after the stack value moved.
        with self.assertRaisesRegex(ScriptFailure, "1000"):
            self.run_leaf(LOCALS_LEAF, bytes([LOCAL_SET, 0, LOCAL_GET, 0]), [b"x"] * 1000)

    def test_skipped_instructions_do_not_read_or_assign(self):
        code = bytes([0, 0x63, LOCAL_GET, 0, 0x51, WREAD, 0x68, 0x51])
        result = self.run_leaf(LOCALS_STREAM_LEAF, code)
        self.assertEqual((result.stack, result.budget_spent), ((b"\x01",), 0))
        with self.assertRaisesRegex(ScriptFailure, "slot"):
            self.run_leaf(LOCALS_STREAM_LEAF, bytes([0, 0x63, LOCAL_GET, 0xff, 0x68, 0x51]))

    def test_cursor_excludes_control_annex_and_requires_eof(self):
        code = bytes([0x51, WREAD])
        pages = pack_pages(b"\x01")
        result = self.run_leaf(STREAM_LEAF, code, pages)
        self.assertEqual((result.stack, result.peak_stack_elements, result.budget_spent),
                         ((b"\x01",), 1, 2))
        tx = make_p2mr_transaction(code, b"\x50\x01", leaf_version=STREAM_LEAF)
        with self.assertRaisesRegex(ValueError, "exhausted"):
            execute_compressed(code, (), tx.control_block, annex=tx.context.annex,
                               sighash_context=tx.context)
        with self.assertRaisesRegex(ValueError, "unconsumed"):
            self.run_leaf(STREAM_LEAF, code, pack_pages(b"\x01\x01"))
        with self.assertRaisesRegex(ScriptFailure, "commitment"):
            execute_compressed(code, pages, tx.control_block[:1] + bytes(32),
                               annex=tx.context.annex, sighash_context=tx.context)

    def test_page_fee_is_independent_of_read_boundaries(self):
        # 239 and 2 bytes: the second read crosses between the two pages.
        code = bytes([2, 239, 0, WREAD, 0x75, 0x52, WREAD, 0x75, 0x51])
        pages = pack_pages(bytes(241))
        self.assertEqual(self.run_leaf(PAGE_PRICED_STACK_LEAF, code, pages).budget_spent, 2)
        self.assertEqual(self.run_leaf(STREAM_LEAF, code, pages).budget_spent, 11)

    def test_split_inputs_use_a_minimal_bounded_count(self):
        program = bytes([0x51, WREAD, 0x87])
        self.assertEqual(self.run_leaf(SPLIT_STREAM_LEAF, program, [b"\x01", b"x", b"x"]).stack,
                         (b"\x01",))
        for fields in ([], [b"\x81"], [b"\x02", b"x"], [b"\x01\x00", b"x", b"x"]):
            with self.assertRaises(ScriptFailure):
                self.run_leaf(SPLIT_STREAM_LEAF, program, fields)
