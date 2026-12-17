"""Precompute the first eight challenge-isogeny steps for the Level I KAT key."""

import json
from pathlib import Path

from comb_basis import ONE, ZERO, add, decode, div, mul, multiple, point_add, scale, short_basis, sub


def square(x):
    return mul(x, x)


def double(point, a24):
    x, z = point
    plus, minus = square(add(x, z)), square(sub(x, z))
    delta = sub(plus, minus)
    term = mul(minus, a24[1])
    return mul(plus, term), mul(delta, add(term, mul(delta, a24[0])))


def quotient(basis, a24, exponent):
    # The same nonspecial degree-four map as iso_xisog_4 and iso_xeval_4.
    # Check the order and excluded (0,0) doubling used by the pinned verifier.
    kernel = basis[0]
    for _ in range(exponent - 2):
        kernel = double(kernel, a24)
    two = double(kernel, a24)
    if kernel[1] == ZERO or ZERO in two or double(two, a24)[1] != ZERO:
        raise ValueError("invalid degree-four kernel in fixed basis")
    x, z = kernel
    xx, zz = square(x), square(z)
    k0, k1, k2 = scale(4, zz), sub(x, z), add(x, z)
    next_basis = []
    for x, z in basis:
        u, v = add(x, z), sub(x, z)
        a, b, c = mul(u, k1), mul(v, k2), mul(mul(u, v), k0)
        plus, minus = square(add(a, b)), square(sub(a, b))
        next_basis.append((mul(add(c, plus), plus), mul(minus, sub(c, minus))))
    return next_basis, (mul(add(zz, xx), sub(zz, xx)), square(zz))


def checkpoints(key):
    vector = json.loads(Path(__file__).with_name("ladder_vector.json").read_text())
    fixture = json.loads(Path(__file__).with_name("rv_vector.json").read_text())
    if key.hex() != fixture["public_key"]:
        raise ValueError("fixed challenge basis belongs to the Level I KAT-0 key")
    a, b, shift, p, q = short_basis(vector)
    q256 = multiple(a, 256, q)
    neg_q256 = (q256[0], scale(-1, q256[1]))
    for prefix in range(256):
        # k = prefix + 256*k'. Map P+prefix*Q, 256*Q and their difference.
        points = (p, q256, point_add(a, p, neg_q256))
        basis = [(div(sub(point[0], shift), b), ONE) for point in points]
        a24 = (decode(vector, "a24x"), ONE)
        for exponent in (130, 128, 126, 124):
            basis, a24 = quotient(basis, a24, exponent)
        curve = sub(scale(4, div(*a24)), (2, 0))
        values = (curve, *(div(*point) for point in basis))
        yield bytes([prefix]) + b"".join(n.to_bytes(41, "little") for value in values for n in value)
        p = point_add(a, p, q)
