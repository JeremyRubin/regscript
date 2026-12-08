"""Variable-time reference for Finney-384 x-only Schnorr with paired SHA-256."""

from hashlib import sha256


P = (1 << 384) - 225_114_369
A = 0
N = 0xfffffffffffffffffffffffffffffffffffffffffffffffe267ad6b9071c17330362ea374cbd1d5136432c91592e0c71
G = (1, 0x74ca6fba6612e219b7e2e1100ca93b9ca808c90a692df81d671c842fceeaed9422614bee9aece32569bd9f8e6eef0065)
WIDTH = 48
PROFILE = b"P2MR/Finney384-SHA256x2/v1"


def encoded(n):
    return n.to_bytes(WIDTH, "big")


def lift_x(x):
    """Return the canonical even-y point for x, or None for an invalid key."""
    if not 0 <= x < P:
        return None
    rhs = (x**3 + 7) % P
    y = pow(rhs, (P + 1) // 4, P)
    if y * y % P != rhs:
        return None
    return (x, P - y if y & 1 else y)


def add(left, right):
    """Add affine points, using None for the point at infinity."""
    if left is None:
        return right
    if right is None:
        return left
    x, y = left
    u, v = right
    if x == u:
        if (y + v) % P == 0:
            return None
        slope = 3 * x * x * pow(2 * y, -1, P) % P
    else:
        slope = (v - y) * pow(u - x, -1, P) % P
    z = (slope * slope - x - u) % P
    return z, (slope * (x - z) - y) % P


def multiply(k, point=G):
    if k < 0:
        raise ValueError("negative Finney-384 scalar")
    result = None
    while k:
        if k & 1:
            result = add(result, point)
        point = add(point, point)
        k >>= 1
    return result


def _secret_point(secret):
    if not 1 <= secret < N:
        raise ValueError("Finney-384 secret must be in [1, n-1]")
    return multiply(secret)


def public_key(secret):
    return encoded(_secret_point(secret)[0])


def sha256_tag_digest(role, branch):
    if branch not in (1, 2):
        raise ValueError("Finney-384 hash branch must be 1 or 2")
    suffix = b"/1" if branch == 1 else b"/2"
    return sha256(PROFILE + b"/" + role + suffix).digest()


def tagged_hash(role, data):
    """Hash the entire transcript in both domains and take the first 48 bytes."""
    first = sha256_tag_digest(role, 1)
    second = sha256_tag_digest(role, 2)
    return sha256(first * 2 + data).digest() + sha256(second * 2 + data).digest()[:16]


def challenge(rx, public, message):
    return int.from_bytes(tagged_hash(b"challenge", rx + public + message), "big") % N


def sign(secret, message, aux=bytes(WIDTH)):
    """Derive an even-y nonce using the paired SHA-256 aux and nonce domains."""
    if len(aux) != WIDTH:
        raise ValueError("Finney-384 auxiliary randomness must be 48 bytes")
    x, y = _secret_point(secret)
    d = N - secret if y & 1 else secret
    public = encoded(x)
    blinded = bytes(a ^ b for a, b in zip(encoded(d), tagged_hash(b"aux", aux)))
    k = int.from_bytes(tagged_hash(b"nonce", blinded + public + message), "big") % N
    if k == 0:
        raise ValueError("Finney-384 nonce reduced to zero")
    x, y = multiply(k)
    rx = encoded(x)
    if y & 1:
        k = N - k
    return rx + encoded((k + challenge(rx, public, message) * d) % N)


def verify(public, message, signature):
    if len(public) != WIDTH or len(signature) != 2 * WIDTH:
        return False
    point = lift_x(int.from_bytes(public, "big"))
    rx = signature[:WIDTH]
    r = int.from_bytes(rx, "big")
    s = int.from_bytes(signature[WIDTH:], "big")
    if point is None or r >= P or s >= N:
        return False
    e = challenge(rx, public, message)
    nonce = add(multiply(s), multiply((-e) % N, point))
    return nonce is not None and nonce[0] == r and nonce[1] % 2 == 0
