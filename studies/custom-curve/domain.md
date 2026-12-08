# Explicit curve test vectors

The curve BIP defines the six-field descriptor, accepts fields up to 66 bytes,
and specifies deterministic point operations for every accepted descriptor.
The test vectors include prime-field and composite-modulus cases.
[Curve BIP](../../register-curves.md#explicit-point-arithmetic) · [Python reference](../../demo/curves/custom_domain.py) · [Arithmetic tests](../../demo/curves/test_custom_domain.py)

| Explicit domain | Field width | Descriptor bytes | Load work excluding dispatch |
| --- | ---: | ---: | ---: |
| Finney-384 | 48 | 289 | 181 |
| P-521 | 66 | 397 | 374 |

From the repository root, regenerate both descriptors and compare them
with the bytes used by the signed fixtures. [Encoded domains](../../demo/curves/domains.json)

```sh
cd bip-pq-suite/demo
python3 -B -m curves.generate_domains | cmp - curves/domains.json
```
