"""Maximize logical SHA-256 blocks per marginal CHAIN tick over legal sizes."""

from fractions import Fraction


def maxima():
    # Larger segment counts only add charges. One or two scalar sources
    # realize the least count for every nonempty prefix up to 1,022 bytes.
    shapes = set()
    for suffix in range(2, 41):  # 1..8 counter bytes plus 1..32 digest bytes
        for prefix in range(1024 - suffix + 1):
            segments = (prefix + 519) // 520
            complete, tail = divmod(prefix, 64)
            padded_tail = (tail + suffix + 9 + 63) // 64
            shapes.add((segments, complete, padded_tail))

    current_max = proposed_max = Fraction(0)
    for segments, complete, padded_tail in shapes:
        # Minimum dispatch, vector decoding and CHAIN setup for this shape.
        fixed = 1 + 2 * ((segments + 7) // 8) + 1 + (segments + 2 + 7) // 8
        for rounds in range(1, 256):
            logical = rounds * (complete + padded_tail)
            current = fixed + complete + rounds * padded_tail
            repeated = rounds - 1
            proposed = current + repeated * complete + (repeated * segments + 7) // 8
            current_max = max(current_max, Fraction(logical, current))
            proposed_max = max(proposed_max, Fraction(logical, proposed))
    return current_max, proposed_max


if __name__ == "__main__":
    current, proposed = maxima()
    assert (current, proposed) == (Fraction(816, 55), Fraction(85, 86))
    print(f"Maximum logical SHA-256 blocks per CHAIN tick: current {current}, proposed {proposed}")
