"""Checks on the scope of result sharing in the routine schedule."""
import unittest

from .compiler import share_results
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
