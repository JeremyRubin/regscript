"""Reference semantics of x-only BIP340SCHNORR on a selected curve."""

from curves.curve_registry import P521, SECP256K1
from curves.custom_domain import joint_multiply
from script_vm import ScriptFailure, tagged_hash

P521_VERIFY_WORK = 2999


def equation_cost(curve):
    """Debit for a fixed-width signature, including the challenge and x lift."""
    if curve.curve_id == SECP256K1:
        return 199
    if curve.curve_id == P521:
        return P521_VERIFY_WORK
    width = curve.width
    limbs = (width + 7) // 8
    fixed_limbs = (width + 3) // 4
    return max((10 * width + 4) * limbs**2, 199 + width * (50 + 4 * fixed_limbs**2))


def challenge_scalar(curve, nonce_x, public_x, message):
    transcript = nonce_x + public_x + message
    digest = tagged_hash(b"BIP0340/challenge", transcript)
    for index in range(1, (curve.width + 31) // 32):
        digest += tagged_hash(b"RegisterScript/BIP340SCHNORR/expand", bytes([index]) + transcript)
    return int.from_bytes(digest[:curve.width], "big") % curve.n


def check_bip340schnorr(curve, public_x, signature, message, *, debit):
    width = curve.width
    if len(public_x) != width or len(signature) != 2 * width or len(message) != 32:
        raise ScriptFailure("wrong operand length for BIP340SCHNORR")
    debit(equation_cost(curve))
    px = int.from_bytes(public_x, "big")
    nonce_x = signature[:width]
    r = int.from_bytes(nonce_x, "big")
    s = int.from_bytes(signature[width:], "big")
    p = curve.p
    if p % 4 != 3 or px >= p or r >= p or s >= curve.n:
        return False

    rhs = (px**3 + curve.a * px + curve.b) % p
    py = pow(rhs, (p + 1) // 4, p)
    if py * py % p != rhs:
        return False
    if py & 1:
        py = p - py
    e = challenge_scalar(curve, nonce_x, public_x, message)
    result = joint_multiply(curve, s, (curve.gx, curve.gy), e, (px, (-py) % p))
    return result is not None and result[0] == r and result[1] % 2 == 0
