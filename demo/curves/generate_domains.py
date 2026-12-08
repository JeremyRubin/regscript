"""Encode the explicit domains used by the two signed fixtures."""

import json

import finney384
import p521
from curves.custom_domain import decode_domain


def descriptor(curve):
    gx, gy = curve.G
    b = (gy * gy - gx**3 - curve.A * gx) % curve.P
    params = (curve.P, curve.A % curve.P, b, gx, gy, curve.N)
    blob = bytes([curve.WIDTH]) + b"".join(curve.encoded(v) for v in params)
    decode_domain(blob, lambda work: None)
    return blob


if __name__ == "__main__":
    print(json.dumps({name: descriptor(curve).hex()
                      for name, curve in (("finney384", finney384), ("p521", p521))}, indent=2))
