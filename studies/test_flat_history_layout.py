"""Conservative recognition of flat programs using a single result ring."""
import unittest

from curves.curve_registry import SECP256K1
from flat_history_layout import HistoryLayout, flat_history_layout
from register_fips205 import emit, static_repeat
from register_vm import (
    SIGSITE_SAVE, STACK_DEST, Op, PolicyOp, TimelockMode,
    policy_const, policy_if, policy_op, stack_items, timelock,
)


class FlatHistoryLayoutTest(unittest.TestCase):
    def test_shapes(self):
        push = emit(Op.READ, STACK_DEST, 16)

        def drain(n):
            return emit(Op.HASH, 0, 16, 1, stack_items(n))

        many = static_repeat(35, push)
        named_checks = b"".join((
            timelock(TimelockMode.ABS_HEIGHT, 3),
            policy_op(PolicyOp.LOADCURVE, 0, 0, SECP256K1),
            policy_op(PolicyOp.SIGSITE, 0, SIGSITE_SAVE, 4),
            policy_op(PolicyOp.BIP340SCHNORR, 2, 3, 4, 5),
        ))
        layouts = (
            ("full group", many + drain(35), HistoryLayout(16, 35)),
            ("reused group", static_repeat(10, many, drain(35)), HistoryLayout(16, 35)),
            ("either arm drains", push + policy_if(0, drain(1), drain(1)), HistoryLayout(16, 1)),
            ("either arm pushes", policy_if(0, push, push) + drain(1), HistoryLayout(16, 1)),
            ("different exit depths", policy_if(0, push, b"") + drain(1), None),
            ("partial group", static_repeat(4, push) + drain(2) + drain(2), None),
            ("underflow", push + emit(Op.JOIN, 0, 2, stack_items(1), stack_items(1)), None),
            ("nested count", static_repeat(255, static_repeat(255, static_repeat(255,
                             static_repeat(255, push)))) + drain(1), None),
            ("register only", emit(Op.READ, 0, 1), HistoryLayout(0, 0)),
            ("different widths", push + emit(Op.READ, STACK_DEST, 8) + drain(2), None),
            ("MUL high destination", policy_op(PolicyOp.MUL, 0, STACK_DEST, 0, 1), None),
            ("indexed observation", policy_op(PolicyOp.PEEK, 1, 0), None),
            ("embedded SUCCESS literal", policy_const(0, bytes([255, 241, 81])), HistoryLayout(0, 0)),
            ("SUCCESS", bytes([255]), None),
            ("policy framing", push + named_checks + drain(1), HistoryLayout(16, 1)),
            ("invalid site destination", policy_op(PolicyOp.SIGSITE, 0, SIGSITE_SAVE, STACK_DEST), None),
        )
        for reason, code, expected in layouts:
            with self.subTest(reason=reason):
                self.assertEqual(flat_history_layout(code), expected)
