"""Time Python P-521 verifiers on the same signed input. Requires PyCryptodome."""

import json
from pathlib import Path
from statistics import median
from timeit import repeat

from Crypto.PublicKey import ECC

from curves.curve_registry import DEFAULT_DOMAIN
from curves.schnorr import challenge_scalar, check_bip340schnorr


def main():
    curve = DEFAULT_DOMAIN
    record = json.loads(Path(__file__).with_name("named_receipts.json").read_text())["default-p521"]
    key, sig, msg = (bytes.fromhex(record[field]) for field in ("public_key", "signature", "sighash"))
    generator = ECC.EccPoint(curve.gx, curve.gy, curve="P-521")

    def builtin_int(key, signature, message):
        return check_bip340schnorr(curve, key, signature, message, debit=lambda _: None)

    def pycryptodome(key, signature, message):
        w = curve.width
        if len(key) != w or len(signature) != 2 * w or len(message) != 32:
            return False
        nonce_x, response = signature[:w], signature[w:]
        r = int.from_bytes(nonce_x, "big")
        s = int.from_bytes(response, "big")
        if int.from_bytes(key, "big") >= curve.p or r >= curve.p or s >= curve.n:
            return False
        try:
            public = ECC.import_key(b"\x02" + key, curve_name="P-521").pointQ
        except ValueError:
            return False
        e = challenge_scalar(curve, nonce_x, key, message)
        nonce = s * generator + ((-e) % curve.n) * public
        if nonce.is_point_at_infinity():
            return False
        x, y = nonce.xy
        return int(x) == r and int(y) % 2 == 0

    for name, verify in (("CPython int and pow", builtin_int), ("PyCryptodome P-521", pycryptodome)):
        if verify(key, sig, msg[:-1] + bytes([msg[-1] ^ 1])):
            raise ValueError(f"{name} accepted a changed digest")

        def check():
            if not verify(key, sig, msg):
                raise ValueError(f"{name} rejected the signed receipt")

        for _ in range(5):
            check()
        elapsed = median(repeat(check, repeat=7, number=15))
        print(f"{name}: {elapsed * 1_000_000 / 15:,.1f} us per verification")


if __name__ == "__main__":
    main()
