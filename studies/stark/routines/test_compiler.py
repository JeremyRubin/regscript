"""Checks on the scope of result sharing in the routine schedule."""
import unittest

from .compiler import Calls, P, PRIME, encode_script_num, policy_const, share_results
from .reference import evaluate
from register_policy import word
from stwo import Step, Value


class SharingTest(unittest.TestCase):
    def test_only_immutable_results_are_shared(self):
        word, other, a, b, first, second = (Value(i, "num", 31) for i in range(6))
        read = Step("read_num", (), (word,), 4)
        read_again = Step("read_num", (), (other,), 4)
        add = Step("add", (word, other), (a,))
        duplicate = Step("add", (word, other), (b,))
        bit = Step("bit", (a,), (first,), 1)
        other_bit = Step("bit", (b,), (second,), 2)
        check = Step("num_equal", (a, b), ())
        steps, aliases = share_results([read, read_again, add, duplicate, bit, other_bit, check, check])
        self.assertEqual(aliases, {b: a})
        self.assertEqual(steps, [read, read_again, add, bit, Step("bit", (a,), (second,), 2),
                                 Step("num_equal", (a, a), ()), Step("num_equal", (a, a), ())])

    def test_word_with_script_negative_zero_bytes_is_true(self):
        x = Value(0, "num", P - 1)
        is_zero = Value(1, "bool", 1)
        zero = Value(2, "literal", 0, b"")
        builder = Calls()
        builder.call(policy_const(PRIME, word(P, builder.word_order)), (), ())
        builder.steps([Step("read_num", (), (x,), 4), Step("not", (x,), (is_zero,)),
                       Step("num_equal", (is_zero, zero), ())])
        evaluate(builder.serialize(), (128).to_bytes(4, "little"))

    def test_biased_subtraction(self):
        x, y, result = (Value(i, "num", P - 1) for i in range(3))
        biased, difference = (Value(i, "num", 2 * P - 1) for i in (3, 4))
        prime = Value(5, "literal", 4, encode_script_num(P))
        steps = [Step("read_num", (), (x,), 4), Step("read_num", (), (y,), 4),
                 Step("add", (x, prime), (biased,)), Step("sub", (biased, y), (difference,)),
                 Step("mod", (difference, prime), (result,))]
        for a, b in ((0, P - 1), (P - 1, 0), (P - 1, P - 1)):
            expected = encode_script_num((a - b) % P)
            check = Step("num_equal", (result, Value(6, "literal", len(expected), expected)), ())
            for exports in ((), (biased,)):
                builder = Calls()
                builder.call(policy_const(PRIME, word(P, builder.word_order)), (), ())
                builder.steps([*steps, check], exports)
                self.assertEqual(biased in builder.ids, bool(exports))
                proof = a.to_bytes(4, "little") + b.to_bytes(4, "little")
                evaluate(builder.serialize(), proof)
