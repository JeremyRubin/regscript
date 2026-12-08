"""Upper bound on coverage of a fresh uniform guarded-graph challenge.

At each required leaf, the transcript must supply a guard state that
can advance to the target. If every visit to that owner opened the same
leaf, the four sibling states must also be reachable. The model grants
all sibling states otherwise. It excludes finding a hash preimage or
collision and does not model the rest of the signature.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, factorial, log2


@cache
def digit_histograms():
    """Count old tuples strictly above a target in each subset of lanes."""
    tuples = [(*edges, 12 - sum(edges)) for edges in product(range(4), repeat=4)]
    joint = Counter()
    guard = Counter()
    for size in range(6):
        for lanes in combinations(range(5), size):
            for target in tuples:
                count = sum(all(old[i] > target[i] for i in lanes) for old in tuples)
                # Inclusion-exclusion over lanes the openings cannot reach.
                joint[count] += (-1)**size
                if lanes == (4,):
                    guard[count] += 1
    return joint, guard


@cache
def eligible_digit_counts(hits):
    """Count choices of one fresh row byte and the `hits` old bytes."""
    joint, guard = digit_histograms()
    all_lanes = sum(weight * count**hits for count, weight in joint.items())
    guard_only = 256**(hits + 1) - sum(weight * count**hits for count, weight in guard.items())
    return all_lanes, guard_only


@cache
def nibble_choices(histories, hits):
    return comb(histories, hits) * 15**(histories - hits)


@cache
def row_coverage(visits):
    """Bound twelve-row eligibility given `visits` at the fresh position."""
    if visits == 0:
        return Fraction(0)
    # b paths match the owner's low nibble, o its full value. In row zero,
    # 30 of the 32 possible owners differ from the target in their low nibble.
    states = {(o, b): comb(visits, b) * comb(b, o) * 30**(visits - b)
              for b in range(1, visits + 1) for o in range(1, b + 1)}

    # For each possible k matches inside b, condition further on c exact
    # owner-and-leaf matches. Unmatched histories' row bytes are unrestricted.
    inside = {}
    for o, b in states:
        for k in range(1, b + 1):
            ways = 0
            for c in range(max(1, k - (b - o)), min(k, o) + 1):
                all_lanes, guard_only = eligible_digit_counts(c)
                digits = all_lanes if c == o else guard_only
                ways += (nibble_choices(o, c) * nibble_choices(b - o, k - c)
                         * digits * 256**(visits - c))
            inside[o, b, k] = ways

    for _ in range(12):
        matches = Counter()
        for (o, b), count in states.items():
            for k in range(1, b + 1):
                matches[k, b] += count * inside[o, b, k]
        # z among the other paths match the fresh leaf nibble. The new owner
        # consists of the old low nibble followed by the fresh leaf nibble.
        states = Counter()
        for (k, b), count in matches.items():
            for z in range(visits - b + 1):
                states[k, k + z] += count * nibble_choices(visits - b, z)
    total = 32**visits * (16**visits * 256**(visits + 1))**12
    return Fraction(sum(states.values()), total)


def coverage_bound(signatures, max_visits=39):
    """Average the row bound over occupancy of a fresh 40-bit position."""
    if signatures < 0 or max_visits < 0:
        raise ValueError("counts must be nonnegative")
    mean = Fraction(signatures, 2**40)
    # For X ~ Bin(signatures, 2^-40), both Pr[X=m] and Pr[X>=m] are
    # bounded by E[choose(X,m)] <= mean**m / m!.
    limit = min(max_visits, signatures)
    total = sum(row_coverage(m) * mean**m / factorial(m) for m in range(1, limit + 1))
    if signatures > limit:
        total += mean**(limit + 1) / factorial(limit + 1)
    return min(Fraction(1), total)


if __name__ == "__main__":
    print("log2(signatures)  -log2(coverage upper bound)")
    for exponent in (32, 35, 37, 38, 39, 40):
        probability = coverage_bound(2**exponent)
        print(f"{exponent:16}  {-log2(probability):.4f}")
