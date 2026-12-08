"""Deterministic public tables for interleaved fixed-base scalar multiplication."""

import finney384
from register_vm import STACK_DEST, policy_const


def point_tables(public, width, rounds, curve=finney384):
    """Entry d sums the points [2^(j*rounds)]base for each set bit j."""
    point = curve.lift_x(int.from_bytes(public, "big"))
    if len(public) != curve.WIDTH or point is None:
        raise ValueError("invalid comb public key")
    tables = []
    for tooth in (curve.G, (point[0], -point[1] % curve.P)):
        entries = [None]
        for j in range(width):
            entries += [curve.add(entry, tooth) for entry in entries]
            if j + 1 < width:
                for _ in range(rounds):
                    tooth = curve.add(tooth, tooth)
        tables.append(entries)
    return tables


def packed_tables(tables, encode=finney384.encoded):
    # Stack depth zero selects the first G entry. Infinity is the empty string.
    return b"".join(policy_const(STACK_DEST, b"" if point is None else encode(point[0]) + encode(point[1]))
                    for table in reversed(tables) for point in reversed(table))
