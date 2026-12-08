"""Single-fresh-challenge bounds for ideal FORS and WCT bottom openings."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, log2, prod


# Complementing the five WCT digits gives values in [0, 31] summing to 37.
LANES = 5
TREES = 5
END = 31
DISTANCE = 37
LEAVES = 512


@cache
def codewords_with_bounds(bounds):
    """Coefficient of x^37 in the product of (1 + ... + x^bound)."""
    if min(bounds) < 0:
        return 0
    total = 0
    for size in range(LANES + 1):
        for subset in combinations(bounds, size):
            remaining = DISTANCE - sum(subset) - size
            if remaining >= 0:
                total += (-1)**size * comb(remaining + LANES - 1, LANES - 1)
    return total


def pair_coverage(codewords):
    """Probability two independent legal openings cover a third legal tuple."""
    total = 0
    for prefix in combinations_with_replacement(range(END + 1), LANES - 1):
        last = DISTANCE - sum(prefix)
        if not prefix[-1] <= last <= END:
            continue
        target = (*prefix, last)
        multiplicity = factorial(LANES) // prod(factorial(n) for n in Counter(target).values())
        # In complement coordinates a lane is uncovered when both samples
        # are below target. Inclusion-exclusion counts pairs covering all lanes.
        pairs = 0
        for size in range(LANES + 1):
            for subset in combinations(target, size):
                bounds = tuple(value - 1 for value in subset) + (END,) * (LANES - size)
                pairs += (-1)**size * codewords_with_bounds(bounds)**2
        total += multiplicity * pairs
    return Fraction(total, codewords**3)


def wct_given_occupancy(r, codewords, pair_probability):
    """Bottom coverage bound when r honest openings have the candidate's position."""
    single = Fraction(r, LEAVES * codewords)
    pair = Fraction(comb(r, 2), LEAVES**2) * pair_probability
    triple = Fraction(comb(r, 3), LEAVES**3)  # Grant all legal tuples for three or more hits.
    legal = Fraction(codewords, 2**20)  # Four unconstrained five-bit fields per tree.
    return (legal * (single + pair + triple))**TREES


def newton_coefficients(values):
    """Expand a polynomial from its values at 0..degree in the binom(r,j) basis."""
    result = []
    while values:
        result.append(values[0])
        values = [b - a for a, b in zip(values, values[1:])]
    return result


def average_over_positions(coefficients, q, address_bits):
    # For R ~ Binomial(q, 2^-h), E[binom(R,j)] = binom(q,j) * 2^(-h*j).
    return sum(c * Fraction(comb(q, j), 1 << (address_bits * j))
               for j, c in enumerate(coefficients))


def main():
    codewords = codewords_with_bounds((END,) * LANES)
    pair = pair_coverage(codewords)
    # Ten FORS trees each have 2^13 leaves. WCT has five cubic per-tree bounds.
    fors = newton_coefficients([Fraction(r, 8192)**10 for r in range(11)])
    wct = newton_coefficients([wct_given_occupancy(r, codewords, pair) for r in range(16)])
    print(f"WCT legal tuples: {codewords}, two-opening coverage of a legal tuple: {pair}")
    print("Negative log2 of the per-fresh-raw-challenge upper bound (rounded)")
    print("Profile           q=2^32    q=2^35    q=2^40    Largest power of two at 2^-128")
    target = Fraction(1, 1 << 128)
    for label, bits, coefficients in (("FORS (40 bits)", 40, fors),
                                      ("WCT (42 bits)", 42, wct),
                                      ("WCT (45 bits)", 45, wct)):
        bounds = [average_over_positions(coefficients, 1 << k, bits) for k in range(bits + 1)]
        first_above = next(k for k, bound in enumerate(bounds) if bound > target)
        scores = "  ".join(f"{-log2(bounds[k]):8.2f}" for k in (32, 35, 40))
        print(f"{label:16} {scores}    2^{first_above - 1}")


if __name__ == "__main__":
    main()
