"""Check the ideal bottom-opening bounds against directly countable cases."""

from fractions import Fraction
from math import comb
import unittest

from bottom_coverage import (
    average_over_positions, codewords_with_bounds, newton_coefficients,
    pair_coverage, wct_given_occupancy,
)
from graph_coverage import eligible_digit_counts, row_coverage


class CoverageTests(unittest.TestCase):
    def test_wct_single_opening(self):
        # Five nonnegative parts sum to 37; at most one can exceed 31.
        legal = comb(41, 4) - 5 * comb(9, 4)
        self.assertEqual(codewords_with_bounds((31,) * 5), legal)
        pair = pair_coverage(legal)
        self.assertEqual(pair, Fraction(40235981023, 1199203696640))
        # In each tree one opening covers one 9-bit index and one 20-bit tuple.
        self.assertEqual(wct_given_occupancy(1, legal, pair), Fraction(1, 2**145))

    def test_binomial_moment(self):
        # Sum directly over all possible occupancy counts with a nontrivial q.
        q, h = 17, 4
        p = Fraction(1, 2**h)
        fors = [Fraction(r, 8192)**10 for r in range(q + 1)]
        direct = sum(comb(q, r) * p**r * (1 - p)**(q - r) * v for r, v in enumerate(fors))
        self.assertEqual(average_over_positions(newton_coefficients(fors[:11]), q, h), direct)

    def test_graph_single_opening(self):
        # One opening fixes the 5-bit owner, 12 leaf nibbles and 12 row bytes.
        self.assertEqual(row_coverage(1), Fraction(1, 2**(5 + 12 * (4 + 8))))

    def test_graph_two_openings_on_a_leaf(self):
        # Counts from enumerating all 256**3 choices of two old bytes and a target.
        self.assertEqual(eligible_digit_counts(2), (2_973_010, 12_172_104))


if __name__ == "__main__":
    unittest.main()
