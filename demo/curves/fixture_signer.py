"""Variable-time signing for public Schnorr test fixtures."""

from hashlib import sha256, shake_256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path


# Load the repository's BIP 340 reference by path when running demo scripts directly.
_reference = Path(__file__).resolve().parents[1] / "vendor" / "bip-0340" / "reference.py"
_spec = spec_from_file_location("bip340_reference", _reference)
assert _spec is not None and _spec.loader is not None
bip340 = module_from_spec(_spec)
_spec.loader.exec_module(bip340)


def tagged_digest(tag, message):
    prefix = sha256(tag).digest()
    return sha256(prefix + prefix + message).digest()


class WideFixtureSigner:
    def __init__(self, arithmetic, domain, profile):
        self.arithmetic = arithmetic
        self.domain = domain
        self.PROFILE = profile
        self.WIDTH = arithmetic.WIDTH

    def public_key(self, secret):
        return self.arithmetic.public_key(secret)

    def challenge(self, nonce_x, public_x, message):
        transcript = nonce_x + public_x + message
        digest = tagged_digest(b"BIP0340/challenge", transcript)
        for i in range(1, (self.WIDTH + 31) // 32):
            digest += tagged_digest(b"RegisterScript/BIP340SCHNORR/expand", bytes([i]) + transcript)
        return int.from_bytes(digest[:self.WIDTH], "big") % self.arithmetic.N

    def sign(self, secret, message):
        c = self.arithmetic
        if not 0 < secret < c.N or len(message) != 32:
            raise ValueError("invalid fixture key or message")
        px, py = c.multiply(secret)
        public = c.encoded(px)
        d = c.N - secret if py & 1 else secret
        # Separate this fixture's nonces from the older wide-curve transcripts.
        seed = b"RegisterScript/BIP340SCHNORR/fixture-nonce/v1" + self.domain + c.encoded(d) + public + message
        nonce = int.from_bytes(shake_256(seed).digest(self.WIDTH + 16), "big") % c.N
        if nonce == 0:
            raise ValueError("fixture nonce reduced to zero")
        rx, ry = c.multiply(nonce)
        if ry & 1:
            nonce = c.N - nonce
        r = c.encoded(rx)
        return r + c.encoded((nonce + self.challenge(r, public, message) * d) % c.N)

    def verify(self, public, message, signature):
        c = self.arithmetic
        if len(public) != self.WIDTH or len(signature) != 2 * self.WIDTH or len(message) != 32:
            return False
        point = c.lift_x(int.from_bytes(public, "big"))
        r = signature[:self.WIDTH]
        s = int.from_bytes(signature[self.WIDTH:], "big")
        if point is None or int.from_bytes(r, "big") >= c.P or s >= c.N:
            return False
        e = self.challenge(r, public, message)
        nonce = c.add(c.multiply(s), c.multiply((-e) % c.N, point))
        return nonce is not None and c.encoded(nonce[0]) == r and not nonce[1] & 1
