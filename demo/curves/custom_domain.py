"""Explicit curve parameters and deterministic projective Register Script arithmetic."""

from dataclasses import dataclass


MAX_WIDTH = 66
MAX_DESCRIPTOR = 1 + 6 * MAX_WIDTH
INFINITY = (0, 1, 0)


@dataclass(frozen=True)
class Domain:
    p: int
    a: int
    b: int
    gx: int
    gy: int
    n: int
    width: int
    curve_id: int | None = None


def decode_domain(blob, debit):
    if not 1 <= len(blob) <= MAX_DESCRIPTOR:
        raise ValueError("invalid descriptor size")
    width = blob[0]
    if not 1 <= width <= MAX_WIDTH or len(blob) != 1 + 6 * width or blob[1] == 0:
        raise ValueError("invalid curve parameter width")
    limbs = (width + 7) // 8
    debit((len(blob) + 7) // 8 + 4 * limbs**2)
    fields = (int.from_bytes(blob[i:i + width], "big") for i in range(1, len(blob), width))
    curve = Domain(*fields, width)
    if curve.p < 5 or curve.p % 2 == 0 or curve.n < 2:
        raise ValueError("invalid field modulus or scalar bound")
    if max(curve.a, curve.b, curve.gx, curve.gy) >= curve.p:
        raise ValueError("noncanonical curve parameter")
    if (curve.gy**2 - curve.gx**3 - curve.a * curve.gx - curve.b) % curve.p:
        raise ValueError("generator outside curve equation")
    return curve


def _point(modulus, x, y, z):
    z %= modulus
    return (x % modulus, y % modulus, z) if z else INFINITY


def jacobian_double(curve, point):
    x, y, z = point
    if z == 0:
        return INFINITY
    p = curve.p
    yy = y * y % p
    zz = z * z % p
    s = 4 * x * yy % p
    m = (3 * x * x + curve.a * zz * zz) % p
    nx = (m * m - 2 * s) % p
    return _point(p, nx, m * (s - nx) - 8 * yy * yy, 2 * y * z)


def jacobian_add(curve, left, right):
    x1, y1, z1 = left
    x2, y2, z2 = right
    if z1 == 0:
        return right
    if z2 == 0:
        return left
    p = curve.p
    zz1, zz2 = z1 * z1 % p, z2 * z2 % p
    u1, u2 = x1 * zz2 % p, x2 * zz1 % p
    s1, s2 = y1 * zz2 * z2 % p, y2 * zz1 * z1 % p
    h, r = (u2 - u1) % p, (s2 - s1) % p
    if h == 0:
        return jacobian_double(curve, left) if r == 0 else INFINITY
    hh = h * h % p
    v, hhh = u1 * hh % p, h * hh % p
    nx = (r * r - hhh - 2 * v) % p
    return _point(p, nx, r * (v - nx) - s1 * hhh, z1 * z2 * h)


def affine(curve, point):
    x, y, z = point
    if z == 0:
        return None
    try:
        inv = pow(z, -1, curve.p)
    except ValueError:  # A nonunit has no affine representative on this trace.
        return None
    inv2 = inv * inv % curve.p
    return x * inv2 % curve.p, y * inv2 * inv % curve.p


def joint_multiply(curve, k1, p1, k2, p2):
    """Return [k1]p1+[k2]p2 using the specified residue-ring trace."""
    if min(k1, k2) < 0:
        raise ValueError("negative scalar")
    left, right = (*p1, 1), (*p2, 1)
    table = (INFINITY, right, left, jacobian_add(curve, left, right))
    result = INFINITY
    for i in reversed(range(max(k1.bit_length(), k2.bit_length()))):
        result = jacobian_double(curve, result)
        index = 2 * ((k1 >> i) & 1) + ((k2 >> i) & 1)
        result = jacobian_add(curve, result, table[index])
    return affine(curve, result)
