"""Variable-time reference for the experimental P-521 x-only Schnorr profile."""

from hashlib import sha256

from register_fips205 import emit
from register_vm import Op, policy_const


P = (1 << 521) - 1
A = -3
B = int("51953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109"
        "e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00", 16)
N = int("1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"
        "fa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409", 16)
G = (
    int("c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3d"
        "baa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66", 16),
    int("11839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e66"
        "2c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650", 16),
)
WIDTH = 66
PROFILE = b"P2MR/P521-SHA256x3/v1"


def encoded(n):
    return n.to_bytes(WIDTH, "big")


def lift_x(x):
    if not 0 <= x < P:
        return None
    rhs = (x**3 + A * x + B) % P
    y = pow(rhs, (P + 1) // 4, P)
    if y * y % P != rhs:
        return None
    return x, P - y if y & 1 else y


def add(left, right):
    if left is None:
        return right
    if right is None:
        return left
    x, y = left
    u, v = right
    if x == u:
        if (y + v) % P == 0:
            return None
        slope = (3 * x * x + A) * pow(2 * y, -1, P) % P
    else:
        slope = (v - y) * pow(u - x, -1, P) % P
    z = (slope * slope - x - u) % P
    return z, (slope * (x - z) - y) % P


def multiply(k, point=G):
    if k < 0:
        raise ValueError("negative P-521 scalar")
    result = None
    while k:
        if k & 1:
            result = add(result, point)
        point = add(point, point)
        k >>= 1
    return result


def _secret_point(secret):
    if not 1 <= secret < N:
        raise ValueError("P-521 secret outside group order")
    return multiply(secret)


def public_key(secret):
    return encoded(_secret_point(secret)[0])


def _tag(role, i):
    return sha256(PROFILE + b"/" + role + b"/" + str(i).encode("ascii")).digest()


def tagged_hash(role, data):
    """Encode nine bits from branch 3 followed by all 256 bits of branches 1 and 2."""
    def digest(i):
        tag = _tag(role, i)
        return sha256(tag + tag + data).digest()
    high = int.from_bytes(digest(3)[:2], "big") >> 7
    return high.to_bytes(2, "big") + digest(1) + digest(2)


def challenge(rx, public, message):
    return int.from_bytes(tagged_hash(b"challenge", rx + public + message), "big") % N


def sign(secret, message, aux=bytes(WIDTH)):
    if len(aux) != WIDTH:
        raise ValueError("expected a 66-byte auxiliary value")
    x, y = _secret_point(secret)
    d = N - secret if y & 1 else secret
    public = encoded(x)
    blinded = bytes(a ^ b for a, b in zip(encoded(d), tagged_hash(b"aux", aux)))
    k = int.from_bytes(tagged_hash(b"nonce", blinded + public + message), "big") % N
    if k == 0:
        raise ValueError("P-521 nonce reduced to zero")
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


def challenge_program(public):
    """Replace the signed x in r0 with the 66-byte unreduced challenge."""
    if len(public) != WIDTH:
        raise ValueError("expected a 66-byte P-521 key")
    rx, message, key, tag, first, second = range(6)
    def hash_branch(i, dest, size):
        return (policy_const(tag, _tag(b"challenge", i))
                + emit(Op.HASH, dest, size, 5, tag, tag, rx, key, message))
    return b"".join((
        emit(Op.SIGHASH, message, 0), policy_const(key, public),
        hash_branch(1, first, 32), hash_branch(2, second, 32), hash_branch(3, rx, 2),
        emit(Op.SLICE, rx, rx, 0, 9, 2), emit(Op.JOIN, rx, 3, rx, first, second),
    ))
