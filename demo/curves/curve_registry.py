"""Assigned LOADCURVE identifiers and their canonical explicit descriptors."""

from dataclasses import replace
from types import MappingProxyType

from curves.custom_domain import decode_domain


def _descriptor(p, a, b, gx, gy, n):
    width = (p.bit_length() + 7) // 8
    fields = (p, a, b, gx, gy, n)
    return bytes([width]) + b"".join(value.to_bytes(width, "big") for value in fields)


# Standards for Efficient Cryptography 2 (SEC 2), version 2.0, section 2.4.1.
# https://www.secg.org/sec2-v2.pdf#page=13
SECP256K1 = 0
P521 = 1

REGISTRY = MappingProxyType({
    SECP256K1: _descriptor(
        2**256 - 2**32 - 977, 0, 7,
        0x79BE667E_F9DCBBAC_55A06295_CE870B07_029BFCDB_2DCE28D9_59F2815B_16F81798,
        0x483ADA77_26A3C465_5DA4FBFC_0E1108A8_FD17B448_A6855419_9C47D08F_FB10D4B8,
        0xFFFFFFFF_FFFFFFFF_FFFFFFFF_FFFFFFFE_BAAEDCE6_AF48A03B_BFD25E8C_D0364141,
    ),
    # SEC 2, section 2.6.1, secp521r1 (NIST P-521).
    # https://www.secg.org/sec2-v2.pdf#page=16
    P521: _descriptor(
        2**521 - 1, 2**521 - 4,
        int("0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109"
            "E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00", 16),
        int("00C6858E06B70404E9CD9E3ECB662395B4429C648139053FB521F828AF606B4D3D"
            "BAA14B5E77EFE75928FE1DC127A2FFA8DE3348B3C1856A429BF97E7E31C2E5BD66", 16),
        int("011839296A789A3BC0045C8A5FB42C7D1BD998F54449579B446817AFBD17273E66"
            "2C97EE72995EF42640C550B9013FAD0761353C7086A272C24088BE94769FD16650", 16),
        int("01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA"
            "51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409", 16),
    ),
})

# Only a numbered load or the initial P-521 selection can install a named
# domain. An explicit descriptor is validated and metered independently.
NAMED_DOMAINS = MappingProxyType({
    curve_id: replace(decode_domain(wire, lambda _: None), curve_id=curve_id)
    for curve_id, wire in REGISTRY.items()
})
DEFAULT_DOMAIN = NAMED_DOMAINS[P521]
