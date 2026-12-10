# Register Script curve verification measurements

The Register Script curve BIP specifies `LOADCURVE`, `BIP340SCHNORR`,
the initial P-521 curve register and the charges for explicit and
registered parameters. The signed transactions below run directly on
the reference interpreter. [Curve BIP](../../register-curves.md) · [Register Script](../../register-script.md) · [Explicit test domains](domain.md)

## Signed spends

These one-input P2MR self-transfers use the signature as the witness stream. Each commits its own script and signs again after adding any
required annex.
Each program obtains its transaction digest with `SIGHASH` and passes it
to `BIP340SCHNORR`.

| Verifier and curve selection | Script bytes | Signature bytes | Work | Annex bytes | Funded weight |
| --- | ---: | ---: | ---: | ---: | ---: |
| `BIP340SCHNORR`, secp256k1 ID 0 | 51 | 64 | 86 | 0 | 530 WU |
| `BIP340SCHNORR`, explicit secp256k1 | 242 | 64 | 5,309 | 4,392 | 5,116 WU |
| `BIP340SCHNORR`, initial P-521 | 81 | 132 | 808 | 0 | 628 WU |
| `BIP340SCHNORR`, P-521 ID 1 | 85 | 132 | 809 | 0 | 632 WU |
| `BIP340SCHNORR`, explicit P-521 | 480 | 132 | 54,199 | 52,974 | 54,006 WU |
| `BIP340SCHNORR`, explicit Finney-384 | 354 | 96 | 17,643 | 16,580 | 17,450 WU |

The default P-521 input has a 250-byte witness and starts with 821
units. Executing the complete program costs 808 and leaves 13. Its
exact minimum starting allowance is therefore 558. The choice of 571
depends only on the signature and key widths. Selecting ID 1 adds four
script bytes and one dispatch. Both fixed-key spends fit without an
annex for every valid signature, since verification has a fixed charge.

In the 51-byte ID 0 leaf, the named curve load costs one work unit,
`SIGHASH` with type `00` costs 26, and `BIP340SCHNORR` costs 51.
Preparing the operands and enforcing the result cost eight units. At revision `efa9e976`, an earlier
transaction-signature instruction used a 44-byte program, 60 units and
523 WU with the same key and output layout. The current program uses
four bytes for the curve load, two for the digest instruction and one
for the message selector.

The previous ID 0 trial committed the public y coordinate and built the
challenge in Script. It occupied 136 script bytes and required a
4,019-byte annex. The previous default P-521 trial occupied 296 script
bytes and weighed 43,535 WU after funding. The wide-curve fixtures use the BIP’s challenge expansion and a
separate nonce domain for fixture signing.
[Explicit receipts](../../demo/curves/receipts.json) · [Registered and default receipts](../../demo/curves/named_receipts.json) · [Fixture signers](../../demo/curves/fixture_signer.py)

## Native verification

The ID 0 backend uses libsecp256k1 x-only parsing and Schnorr signature
verification. ID 1 lifts the public x coordinate by exponentiation,
checks that squaring recovers the curve equation, and uses the OpenSSL
named P-521 group for joint multiplication. Explicit parameters use a
fixed-capacity implementation of modular exponentiation, inversion and
the specified Jacobian formulas, including for a literal copy of a
registered curve. The replay compares each signed result against the Python
VM. [Native verifier](../../interpreter/native_curve.c) · [Explicit arithmetic](../../interpreter/explicit_curve.c) · [Conformance cases](../../demo/curves/check_native_cases.py)

In the earlier OpenSSL experiment, the timing harness used
OpenSSL’s compressed-point decoder for P-521. On an Apple M4 with Clang
21, libsecp256k1 0.6.0 and OpenSSL 3.6.2,
the named secp256k1 check took 15.6 µs and the named P-521 check
235.5 µs. The generic backend took 165.4 µs and 1,060.2 µs on the
identical key, signature and message for each curve. These medians cover seven sets of 150 verifications after 25
warmups on an already selected domain. Each call includes the lift,
challenge and equation. The time for an individual signed spend does
not establish a worst-case consensus charge. [Native replay](../../demo/curves/native_replay.py) · [Resource bounds](../../validation-dos-audit.md)

### Python curve support

CPython's `ssl` can select a named group for TLS key exchange. For a
Schnorr check, the standard-library reference uses integer arithmetic
and modular `pow`. PyCryptodome exposes native P-521 points to Python.
Its verifier here decompresses the even-y key and computes the two
scalar multiples using the public point API. The C verifier uses
OpenSSL's joint multiplication. [Python SSL](https://docs.python.org/3.14/library/ssl.html#ssl.SSLContext.set_ecdh_curve) · [PyCryptodome ECC](https://pycryptodome.readthedocs.io/en/latest/src/public_key/ecc.html)

| Backend on the annex-free default P-521 receipt | Median per verification |
| --- | ---: |
| CPython 3.14.2, built-in integers and `pow` | 10.89 ms |
| PyCryptodome 3.23.0, named P-521 points | 2.53 ms |
| C verifier, OpenSSL 3.6.2 named P-521 | 0.237 ms |

Each backend verified the same 132-byte signature over the same 32-byte
transaction digest and rejected a changed digest. Timings include the
key lift, challenge and equation. The Python results on this Apple M4
are medians of seven sets of 15 calls after five warmups. To repeat
them with PyCryptodome installed in an optional environment, run
`python3 -B -m curves.compare_python`
from the demo directory. [Python comparison](../../demo/curves/compare_python.py)

BrainpoolP512r1 is a separate 512-bit curve. In a second experiment,
Python's `ctypes` called OpenSSL's named-group routines on separately
signed transaction digests. Brainpool took 491 µs for a 128-byte
signature. P-521 took 240 µs for a 132-byte signature through the same
wrapper. [BrainpoolP512r1 parameters](https://www.rfc-editor.org/rfc/rfc5639.html#section-3.7)

## Reproduction

From the repository root, replay a signed spend and its full work
accounting. Pass `--generate` to sign again. The curve tests run under
the ordinary demo test discovery. [Fixture runner](../../demo/curves/run.py)

```sh
cd demo
python3 -B -m curves.run default-p521
python3 -B -m curves.run named-secp256k1
python3 -B -m curves.run finney384
python3 -B -m unittest discover -s curves -t .
```

From the same directory, build the native verifier using OpenSSL and
libsecp256k1 with its extrakeys and schnorrsig modules enabled. The first
command after compilation verifies all six signed transactions. The second
compares native and Python results on arithmetic and signature vectors.
Pass `--time` to the replay to measure verification on the signed fixtures.

```sh
cc -std=c11 -O3 curves/equation.c ../interpreter/native_curve.c \
  ../interpreter/explicit_curve.c ../interpreter/sha256.c \
  ../interpreter/generated/curve_kernels.c \
  $(pkg-config --cflags --libs libcrypto libsecp256k1) -o /tmp/custom-schnorr
python3 -B -m curves.native_replay /tmp/custom-schnorr
python3 -B -m curves.check_native_cases /tmp/custom-schnorr
```
