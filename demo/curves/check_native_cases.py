"""Cross-check native x-only verification against the reference and BIP 340 vectors."""

import argparse
import csv
import json
import subprocess
from pathlib import Path

from curves.curve_registry import P521, REGISTRY, SECP256K1
from curves.custom_domain import decode_domain, joint_multiply
from curves.schnorr import challenge_scalar, check_bip340schnorr


HERE = Path(__file__).resolve().parent


def compare(binary, label, descriptor, key, signature, message, expected, curve_id=None):
    domain = decode_domain(descriptor, lambda _: None)
    reference = check_bip340schnorr(domain, key, signature, message, debit=lambda _: None)
    if reference != expected:
        raise AssertionError(f"{label}: reference={reference}, expected={expected}")
    selectors = [descriptor.hex()]
    if curve_id is not None:
        selectors.append(f"id:{curve_id}")
    for selector in selectors:
        command = [binary, selector, key.hex(), signature.hex(), message.hex()]
        result = subprocess.run(command, capture_output=True, text=True)
        if result.returncode != (0 if expected else 1):
            raise AssertionError(f"{label}: native={result.returncode}, expected={expected}, "
                                 f"stderr={result.stderr}")


def check_explicit_widths(binary):
    # For these primes, y^2 = x^3 - 2x has p+1 points. In particular the
    # public fixture scalars can be negated modulo p+1 to select even y.
    for bits in (7, 31, 61, 127, 521):
        width = (bits + 7) // 8
        p = (1 << bits) - 1
        n = p + 1
        descriptor = bytes([width]) + b"".join(
            value.to_bytes(width, "big") for value in (p, p - 2, 0, 2, 2, n)
        )
        curve = decode_domain(descriptor, lambda _: None)
        base = (2, 2)
        secret, nonce = p // 7, p // 5
        x, y = joint_multiply(curve, secret, base, 0, base)
        rx, ry = joint_multiply(curve, nonce, base, 0, base)
        if y & 1:
            secret = n - secret
        if ry & 1:
            nonce = n - nonce
        key = x.to_bytes(width, "big")
        r = rx.to_bytes(width, "big")
        message = bytes(32)
        e = challenge_scalar(curve, r, key, message)
        signature = r + ((nonce + e * secret) % n).to_bytes(width, "big")
        compare(binary, f"explicit width {width}", descriptor, key, signature, message, True)
        compare(binary, f"explicit width {width} wrong message", descriptor,
                key, signature, b"\x01" + message[1:], False)


def check(binary):
    prime = (1, 7, 1, 2, 1, 2, 4)
    composite = (1, 35, 0, 1, 4, 10, 37)
    cases = (
        ("valid signature", prime, 0, (0, 1), bytes(32), True),
        ("changed message", prime, 0, (0, 1), bytes([1]) * 32, False),
        ("x at modulus", prime, 7, (0, 1), bytes(32), False),
        ("nonce x at modulus", prime, 0, (7, 1), bytes(32), False),
        ("response at bound", prime, 0, (0, 4), bytes(32), False),
        ("nonresidue", prime, 2, (0, 1), bytes(32), False),
        ("reduced challenge on composite", composite, 0, (0, 0), bytes(32), True),
        ("failed lift on composite", composite, 4, (4, 1), bytes(32), False),
        ("unsupported lift modulus", (1, 5, 0, 1, 0, 1, 3), 0, (0, 1), bytes(32), False),
    )
    for label, params, key, sig, message, expected in cases:
        compare(binary, label, bytes(params), bytes([key]), bytes(sig), message, expected)

    count = 0
    with (HERE.parent / "vendor" / "bip-0340" / "test-vectors.csv").open(newline="") as vector_file:
        for vector in csv.DictReader(vector_file):
            message = bytes.fromhex(vector["message"])
            if len(message) != 32:
                continue
            compare(binary, f"BIP 340 vector {vector['index']}", REGISTRY[SECP256K1],
                    bytes.fromhex(vector["public key"]), bytes.fromhex(vector["signature"]),
                    message, vector["verification result"] == "TRUE", SECP256K1)
            count += 1

    record = json.loads((HERE / "named_receipts.json").read_text())["default-p521"]
    key, signature, message = (bytes.fromhex(record[k]) for k in ("public_key", "signature", "sighash"))
    p521 = decode_domain(REGISTRY[P521], lambda _: None)
    checks = (
        ("signed P-521", key, signature, message, True),
        ("changed P-521 message", key, signature, bytes([message[0] ^ 1]) + message[1:], False),
        ("P-521 response at bound", key, signature[:66] + p521.n.to_bytes(66, "big"), message, False),
        ("P-521 public x at modulus", p521.p.to_bytes(66, "big"), signature, message, False),
        ("P-521 public x nonresidue", (3).to_bytes(66, "big"), signature, message, False),
    )
    for label, key, signature, message, expected in checks:
        compare(binary, label, REGISTRY[P521], key, signature, message, expected, P521)
    check_explicit_widths(binary)
    print(f"Native and reference agree on {len(cases)} arithmetic cases, {count} BIP 340 vectors, "
          f"{len(checks)} P-521 cases, and the explicit width fixtures")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    check(parser.parse_args().binary.resolve())
