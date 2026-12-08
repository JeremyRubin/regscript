"""Wire order, operand boundaries and execution of numbered LOADCURVE."""

import unittest

from curves.curve_registry import REGISTRY
from inline_repeat import compact_size
from register_fips205 import byte, static_repeat, zeros
from register_vm import PolicyOp, policy_const, policy_if, policy_op
from script_vm import ScriptFailure
from test_register_control import run_program


LOAD = policy_op(PolicyOp.LOADCURVE, 0)
NUMBERED = LOAD + b"\x00"
FAIL = policy_op(PolicyOp.VERIFY, 0, byte(0))


class RegistryVMTests(unittest.TestCase):
    def test_known_number_selects_prevalidated_domain(self):
        annex = b"\x50" + bytes(1000)
        for index, descriptor in REGISTRY.items():
            with self.subTest(index=index):
                numbered = NUMBERED + compact_size(index)
                result = run_program(numbered, annex=annex)
                explicit = run_program(LOAD + descriptor, annex=annex)
                self.assertEqual(result.decoded_positions, 1)
                self.assertEqual(result.budget_spent, 1)
                self.assertGreater(explicit.budget_spent, result.budget_spent)
                with self.assertRaisesRegex(ScriptFailure, "verification failed"):
                    run_program(numbered + FAIL, annex=annex)

    def test_unknown_number_short_circuits_in_wire_order(self):
        for number in (2, 252, 253, 65535, 65536, 1 << 32, (1 << 64) - 1):
            with self.subTest(number=number):
                marker = NUMBERED + compact_size(number)
                # The selected arm fails and the number is in an unexecuted
                # REPEAT. The malformed instruction after the IF goes unread.
                code = FAIL + policy_if(byte(1), FAIL, static_repeat(2, marker)) + b"\xb0"
                result = run_program(code, b"unused witness")
                self.assertEqual((result.decoded_positions, result.budget_spent), (0, 0))

    def test_scanner_rejects_malformed_number_before_later_success(self):
        for field in (b"", b"\xfd\xfd", b"\xfd\x01\x00", b"\xfe\xff\xff\x00\x00",
                      b"\xff\xff\xff\xff\xff\x00\x00\x00\x00"):
            with self.subTest(field=field.hex()), self.assertRaisesRegex(ScriptFailure, "CompactSize"):
                # The enclosing branch provides a byte boundary. A truncated
                # number cannot borrow bytes from the following instruction.
                run_program(policy_if(zeros(0), NUMBERED + field) + NUMBERED + compact_size(253))

    def test_numbered_marker_in_literal_is_data(self):
        marker = NUMBERED + compact_size(253)
        with self.assertRaisesRegex(ScriptFailure, "verification failed"):
            run_program(policy_const(1, marker) + FAIL)
        # The six marker bytes exactly fill the literal parameters of this
        # one-byte curve. The false IF skips the load at execution.
        explicit = LOAD + b"\x01" + marker
        self.assertEqual(run_program(policy_if(zeros(0), explicit)).decoded_positions, 1)
