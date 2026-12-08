# Native P-521 and Finney-384 arithmetic

A P-521 field product took about half as long with Mersenne reduction
as with general division on the tested machine. Finney-384 also has a
prime that admits fast reduction. With both primes using explicit folds,
P-521 multiplication with 66-byte inputs took 1.33–1.35 times as long as Finney's
48-byte product. These are native measurements on an Apple M4 using
Clang 21.1.8 at `-O3` and OpenSSL 3.6.2. The signed Register Script
experiments use their own work rules. [Register Script results](p521.md)

## Field arithmetic

For $p=2^k-c$, decompose an exact product as $t=L+2^kH$, with
$0\le L<2^k$. Then $t\bmod p=(L+cH)\bmod p$. For P-521,
$c=1$, and the sum of the two parts of a product of canonical inputs
is below $2p$. A single conditional subtraction produces the residue.
For Finney, $k=384$ and $c=225114369$. A second fold leaves a value
below $2^{384}+c^2<2p$.

The benchmark imports both operands and the supplied modulus, checks
operand ranges, computes the exact product or square, reduces it,
and emits the result at the modulus width. The modulus-specific
methods compare the supplied modulus against their expected constant.
The three reduction methods use OpenSSL's general remainder
(`BN_nnmod`), explicit shifts and additions for the folds described
above, and OpenSSL's specialized `BN_nist_mod_521`. Scratch allocations
are reused in each method. [Benchmark source](finney-modular/bench_p521.c)

| Native kernel | Median, run 1 (ns) | Median, run 2 (ns) |
| --- | ---: | ---: |
| SHA-256, one compression block | 36.41 | 36.39 |
| Finney-384, general product | 690.61 | 677.85 |
| Finney-384, folded product | 374.62 | 370.11 |
| Finney-384, general square | 692.18 | 711.58 |
| Finney-384, folded square | 382.91 | 381.19 |
| P-521, general product | 1,018.15 | 1,005.76 |
| P-521, folded product | 499.39 | 499.08 |
| P-521, OpenSSL NIST product | 491.71 | 492.48 |
| P-521, general square | 1,050.01 | 998.67 |
| P-521, folded square | 502.52 | 500.55 |
| P-521, OpenSSL NIST square | 492.83 | 491.85 |

Each value is the median of nine timed samples following warmup.
Each sample uses 100,000 field operations or 500,000 SHA-256
compressions. Measurement order rotates between samples. Results for
32 operand pairs per field agree with an independently computed Python
integer transcript. Separate checks exercise zero, the maximum field
element, a noncanonical input, and an unexpected modulus.

## Native Schnorr verification

The independent verifier uses OpenSSL's elliptic-curve point operations.
It parses the x-only public key, lifts it to even y, and constructs
the study's domain-separated challenge from the nonce x, public key and
32-byte transaction digest. It checks scalar and coordinate ranges and
verifies that $[s]G-[e]P$ is finite with the signed x and even y. It
accepts the signatures in the P-521 stock, modular-window and direct
scalar-multiplication receipts. [Verifier](finney-modular/verify_curves.c)
· [Signed fixtures](finney-modular/receipts.json)

| Curve implementation | Median, run 1 (µs) | Median, run 2 (µs) |
| --- | ---: | ---: |
| OpenSSL named P-521 | 420.32 | 362.12 |
| Explicit P-521 parameters | 1,334.97 | 1,132.85 |
| Explicit Finney-384 parameters | 630.05 | 654.42 |

These timings use the signed eight-bit window fixture for each curve
and cover one Schnorr check on its precomputed sighash. Each sample
verifies the same key, message and signature 500 times, following
25 warmup verifications. Each run reports the median of five samples.
The curve group and BIGNUM context are constructed once. Key lifting,
tagged hashing, joint scalar multiplication and final affine comparison
are repeated on every call. The named and explicit P-521 rows use the
same parameters and signature. The difference measures the effect of selecting
OpenSSL's named group on this host.

## Reproduction

From the repository root, build the two programs with OpenSSL available
through `pkg-config`. The field benchmark also checks each arithmetic
implementation before timing it.

```sh
dir=bip-pq-suite/studies/finney-modular
cc -std=c11 -O3 "$dir/bench_p521.c" $(pkg-config --cflags --libs libcrypto) -o /tmp/bench-p521
cc -std=c11 -O3 "$dir/verify_curves.c" $(pkg-config --cflags --libs libcrypto) -o /tmp/verify-curves
/tmp/bench-p521
```

To check the signatures in every P-521 receipt, use the named group.
For the timing comparison, run both P-521 group modes and the Finney
mode on their eight-bit fixtures with `--time`.

```python
import json
import subprocess
from pathlib import Path

receipts = json.loads(Path("bip-pq-suite/studies/finney-modular/receipts.json").read_text())

def verify(mode, record, *options):
    fields = [record[key] for key in ("public_key", "sighash", "signature")]
    subprocess.run(["/tmp/verify-curves", mode, *fields, *options], check=True)

for name, record in receipts.items():
    if name.startswith("p521-"):
        verify("p521", record)

for mode, name in (("p521", "p521-signed8"), ("explicit-p521", "p521-signed8"),
                   ("finney", "signed8")):
    verify(mode, receipts[name], "--time")
```
