"""Build a fixed-key comb from SQIsign's public Kummer basis."""

from field_mul import PRIME

ONE = (1, 0)
ZERO = (0, 0)


def add(a, b):
    return ((a[0] + b[0]) % PRIME, (a[1] + b[1]) % PRIME)


def sub(a, b):
    return ((a[0] - b[0]) % PRIME, (a[1] - b[1]) % PRIME)


def mul(a, b):
    return ((a[0]*b[0] - a[1]*b[1]) % PRIME, (a[0]*b[1] + a[1]*b[0]) % PRIME)


def scale(n, a):
    return (n*a[0] % PRIME, n*a[1] % PRIME)


def div(a, b):
    norm = (b[0]**2 + b[1]**2) % PRIME
    return scale(pow(norm, -1, PRIME), mul(a, (b[0], -b[1])))


def decode(vector, name):
    raw = bytes.fromhex(vector[name])
    value = tuple(int.from_bytes(raw[i:i+41], "little") for i in (0, 41))
    if len(raw) != 82 or max(value) >= PRIME:
        raise ValueError(f"noncanonical coordinate {name}")
    return value


def affine_x(vector, point):
    return div(decode(vector, point + "x"), decode(vector, point + "z"))


def point_add(curve_a, p, q):
    if p is None:
        return q
    if q is None:
        return p
    x, y = p
    u, v = q
    if x != u:
        slope = div(sub(v, y), sub(u, x))
    elif add(y, v) == ZERO:
        return None
    else:
        slope = div(add(scale(3, mul(x, x)), curve_a), scale(2, y))
    nx = sub(sub(mul(slope, slope), x), u)
    return nx, sub(mul(slope, sub(x, nx)), y)


def multiple(curve_a, k, p):
    r = None
    for bit in bin(k)[2:]:
        r = point_add(curve_a, r, r)
        if bit == "1":
            r = point_add(curve_a, r, p)
    return r


def short_basis(vector):
    # Choose the Montgomery model B*y^2 = x^3 + A*x^2 + x with y(Q)=1.
    # x(P-Q) then determines y(P), including its sign, without a square root.
    if decode(vector, "a24z") != ONE:
        raise ValueError("expected normalized A24")
    a = sub(scale(4, decode(vector, "a24x")), (2, 0))
    xp, xq, diff = (affine_x(vector, name) for name in ("p", "q", "pmq"))

    def cubic(x):
        return mul(x, add(ONE, mul(x, add(x, a))))

    b = cubic(xq)
    dx = sub(xp, xq)
    term = mul(add(add(a, diff), add(xp, xq)), mul(dx, dx))
    yp = div(sub(sub(term, cubic(xp)), b), scale(2, b))
    if dx == ZERO or mul(b, mul(yp, yp)) != cubic(xp):
        raise ValueError("invalid fixed difference point")

    # u = B*x + A*B/3 and v = B^2*y give the short Weierstrass model.
    third = pow(3, -1, PRIME)
    shift = scale(third, mul(a, b))
    bb = mul(b, b)
    curve_a = mul(bb, sub(ONE, scale(third, mul(a, a))))
    p = (add(mul(b, xp), shift), mul(bb, yp))
    q = (add(mul(b, xq), shift), bb)
    # The Level I challenge basis spans E[2^130]. Distinct nonzero images
    # at order two prove that P,Q are independent. This also rules out
    # exceptional mixed additions for every public comb digit.
    p2, q2 = (multiple(curve_a, 1 << 129, point) for point in (p, q))
    if p2 is None or q2 is None or p2 == q2 or p2[1] != ZERO or q2[1] != ZERO:
        raise ValueError("expected an independent Level I challenge basis")
    return curve_a, b, shift, p, q


def comb_table(curve_a, p, q, teeth):
    columns = (128 + teeth - 1) // teeth
    # Each digit represents a sum of [2^(j*columns)]Q. Add -P to every
    # entry so a round doubles P+kQ and adds -P+dQ, recovering P+(2k+d)Q.
    table = [(p[0], scale(-1, p[1]))]
    tooth = q
    for j in range(teeth):
        table += [point_add(curve_a, base, tooth) for base in table]
        if j + 1 < teeth:
            tooth = multiple(curve_a, 1 << columns, tooth)
    return table
