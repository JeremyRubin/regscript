"""Transaction binding and execution boundaries for ancestor-scoped SIGHASH."""

from dataclasses import replace
from hashlib import sha256
import unittest

from fips205_spend import make_p2mr_transaction
from register_deque import deque_program
from register_fips205 import byte, emit
from register_policy import PolicyOp as P
from register_vm import (DEQUE_LEAF_VERSION, STACK_LEAF_VERSION, Op, execute_register,
                         policy_if, policy_op)
from script_vm import ScriptFailure, tagged_hash


def checker(depth, dst):
    return deque_program([], policy_op(P.SIGSITE, 0, byte(7))
                         + policy_op(P.SIGHASH_ANCESTOR_DEPTH_N, dst, depth)
                         + emit(Op.READ, 0, 32) + emit(Op.VERIFY_EQUAL, dst, 0))


class AncestorSighashTests(unittest.TestCase):
    def test_unequal_depths_share_only_the_selected_commitment(self):
        shallow, deep, inner = checker(1, 1), checker(2, 1), checker(1, 2)
        annex = b"\x50ancestor"
        tapleaf = make_p2mr_transaction(shallow, leaf_version=DEQUE_LEAF_VERSION).context.tapleaf_hash
        a, b, c = map(tapleaf, (shallow, deep, inner))
        bc = tagged_hash(b"TapBranch", b"".join(sorted((b, c))))
        tx = make_p2mr_transaction(shallow, annex, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=bc)
        ctx = tx.context
        # Both selected depths reach the same output root. The third leaf
        # is in that tree but its own opcode selects the interior (b,c) node.
        def digest(node, site=7):
            return tagged_hash(b"RegScript/AncestorSighash",
                               b"\x00" + ctx.sigmsg(0) + node + b"\x00" + site.to_bytes(4, "little"))

        def spend(program, path, message, context=ctx):
            return execute_register(program, [message], b"\xdb" + path, sighash_context=context,
                                    annex=context.annex)

        shared = digest(tx.output_program)
        shallow_result = spend(shallow, bc, shared)
        deep_result = spend(deep, c + a, shared)
        self.assertEqual(deep_result.budget_spent - shallow_result.budget_spent, 3)
        spend(inner, b + a, digest(bc))
        for message in (shared, digest(bc, site=8), ctx.digest(inner, 7)):
            with self.assertRaises(ScriptFailure):
                spend(inner, b + a, message)
        for changed in (replace(ctx, annex=b"\x50other"), replace(ctx, input_index=1),
                        replace(ctx, sha_outputs=sha256(b"other output").digest())):
            with self.assertRaises(ScriptFailure):
                spend(shallow, bc, shared, changed)
        with self.assertRaisesRegex(ScriptFailure, "commitment mismatch"):
            spend(deep, b + a, shared)

    def test_depth_byte_scan_and_execution(self):
        op = policy_op(P.SIGHASH_ANCESTOR_DEPTH_N, 0)

        def run(code, version=DEQUE_LEAF_VERSION):
            tx = make_p2mr_transaction(code, leaf_version=version)
            return execute_register(code, [b""], tx.control_block, sighash_context=tx.context)

        for n in (0, 2, 129, 255):
            instruction = op + bytes((n,))
            with self.assertRaises(ScriptFailure):
                run(deque_program([], instruction))
            self.assertEqual(run(deque_program([], policy_if(0x20, instruction))).decoded_positions, 1)
        with self.assertRaises(ScriptFailure):
            run(deque_program([], policy_if(0x20, op)))
        self.assertEqual(run(op, STACK_LEAF_VERSION).decoded_positions, 0)
