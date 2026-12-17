# Wide modular arithmetic for Finney-384

Two wide modular instructions help cut the 16-bit-window Finney-384
self-transfer from 380,835 to 33,180 WU in this experiment. The smaller
program also batches lookup roots and replaces quotient witnesses with
direct field checks. The comparison uses a patched interpreter and
experimental work prices.

Each instruction takes three equal-width unsigned big-endian
values, `a`, `b` and `m`, from 1 to 520 bytes. The modulus has a
nonzero first byte and is at least two. Both inputs must be less than
the modulus. `SUBMOD` returns `(a-b) mod m` and `MULMOD` returns
`a*b mod m`, encoded at the modulus width. No primality assumption is
required. Finney uses 48-byte operands.

For `k = ceil(width/8)`, the trial charges `4k` for subtraction and
`4k + 3k²` for multiplication, plus one dispatch. The interpreter
charges before converting or multiplying the operands. These prices
are experimental. The published draft reserves these two encodings for
success. The runner checks that the patched interpreter decodes every
instruction before counting a spend as verified.

## Authenticated lookup windows

The same fixture key signs a new P2MR self-transfer for each program and
annex. Weight includes the complete transaction. Capacity counts use a
4,000,000-WU block. Argument bytes count only the stream presented to
the verifier.

| Window verifier | Script bytes | Argument bytes | Annex bytes | VM work | Weight | Spends/block |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Published 64-bit rules, 16-bit windows | 117,487 | 43,940 | 218,801 | 379,493 | 380,835 | 10 |
| First modular trial, 16-bit windows | 7,831 | 32,081 | 0 | 32,926 | 40,462 | 98 |
| Batched roots, 8-bit windows | 549 | 38,993 | 20,422 | 60,218 | 60,546 | 66 |
| Batched roots, 16-bit windows | 549 | 32,081 | 0 | 31,756 | 33,180 | 120 |

Each of the 49 affine additions in the 16-bit verifier checks a supplied
slope, then computes both output coordinates. This removes 7,203 quotient
bytes and 4,656 coordinate bytes from the published proof. Of the
remaining 32,081 bytes, 24,832 are Merkle siblings, 4,800 are authenticated
point coordinates, 2,352 are slopes, 96 are the signature, and one selects
the starting offset. Setup derives 48 tables of 65,536 points from the
public key, plus a 256-entry offset table. Eight-bit windows require
96 tables of 256 points and 97 additions. [Published field verifier](../finney384.md)

The 549-byte script commits to the ordered list of window roots. The
verifier reconstructs each root from the scalar digit, point and path,
hashes consecutive groups of 24 roots, then hashes the group digests in
order and checks the single commitment in the leaf. The shape and widths
are fixed by the program. Two nested counted loops can now share the
whole opening and addition routine. The verifier checks the response
scalar's range with `SUBMOD(s,s,n)` and compares the final x coordinate
and y parity to the signature. [Compiler and proof builder](windowed.py)

## Recovering table points from slopes

In every ordinary addition the prover already supplies the slope $m$.
The verifier can therefore read just $x_2$, derive
$y_2=y_1+m(x_2-x_1)\pmod p$, and hash the resulting 96-byte point.
It requires $x_2\ne x_1$ and checks the ordered Merkle commitments.
A slope leading to the opposite valid y for the very same x changes
the authenticated point. The final offset correction still authenticates
both coordinates. [Reconstruction](windowed.py) · [Binding tests](test_modular.py)

For a radix-$2^w$ digit $d$ of a scalar and a known window base $A$,
let $H=[2^{-1}\bmod n]A$. Then
$[d]A=[2d-(2^w-1)]H+[2^w-1]H$. The second term is fixed at setup.
The table only needs the positive odd multiples of $H$. The verifier
derives the index and sign from the signed response or the calculated
challenge. It recovers the point used in the addition, undoes its sign
when hashing the positive table entry, and checks the same full SHA-256
commitment. The starting offset and final correction cancel the fixed
bias and allow ordinary distinct-x additions. [Signed-window construction](signed_windows.py)

| Window encoding | Regular table entries at setup | Script bytes | Argument bytes | Annex bytes | VM work | Weight | Spends/block |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Unsigned 16-bit, recover y | 3,145,728 | 545 | 29,777 | 825 | 31,363 | 31,691 | 126 |
| Signed 8-bit | 12,288 | 611 | 31,313 | 29,431 | 61,487 | 61,905 | 64 |
| Signed 12-bit | 131,072 | 610 | 29,265 | 11,977 | 41,967 | 42,393 | 94 |
| Signed 16-bit | 1,572,864 | 610 | 28,241 | 3,343 | 32,365 | 32,731 | 122 |
| Signed 17-bit | 2,884,608 | 750 | 28,113 | 2,264 | 31,306 | 31,664 | 126 |
| Signed 18-bit | 5,505,088 | 748 | 27,985 | 1,089 | 29,970 | **30,358** | **131** |

These counts exclude the same 256-entry offset table in every row.
The 18-bit layout has 21 full windows and one six-bit window per
scalar. Its 27,985 argument bytes comprise **23,424 sibling bytes**,
4,224 bytes for 44 x coordinates and slopes, 192 offset point bytes,
one offset selector, a final 48-byte slope and the 96-byte signature.
Moving from 17 to 18 bits increases regular table entries by 91% to
save 1,306 WU. The resulting 18-bit spend weighs 25.0% less than the
first 40,462-WU modular trial.

### Reusing tables across interleaved bits

A 16-bit digit can be assembled from every $k$th bit of a scalar.
This gives $k$ groups of digits that use the same tables. The verifier
works from the most significant group to the least, doubling its one
accumulator between groups. The initial offset's contribution grows to
$2^{k-1}$ times its initial value. The final correction cancels it and
the signed-digit bias. Each group checks its reconstructed roots against
the same ordered list. All three spends still authenticate 48 opened
points and 23,296 bytes of Merkle siblings. [Compiler and prover](lanes.py)

| Interleaved groups | Regular setup entries | Extra doublings | Script bytes | Argument bytes | Annex bytes | Weight | Spends/block |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 1,572,864 | 0 | 610 | 28,241 | 3,343 | 32,731 | 122 |
| 2 | 786,432 | 1 | 976 | 28,289 | 7,675 | 37,477 | 106 |
| 4 | 393,216 | 3 | 1,107 | 28,385 | 9,151 | 39,181 | 102 |
| 8 | 196,608 | 7 | 1,363 | 28,577 | 12,121 | 42,600 | 93 |

The four-group version takes one eighth as many regular setup entries as
the first unsigned modular trial and fits 102 spends per block. The
cost of sharing is the work to assemble the strided digits and check
the extra tangent slopes. At every step the initial offset has a nonzero
power-of-two coefficient modulo the group order. Each ordinary addition
therefore rules out at most two starting offsets due to equal x. A finite
point in this odd prime-order group doubles to another finite point.

## Direct scalar multiplication

Both direct verifiers compute $[s]G-[e]P$ with two fixed-base combs.
A comb table entry sums a subset of precomputed powers of two of its
base. Each round doubles the accumulator and adds one selected point
from each table. The compiler derives both tables from the public key
and embeds them in the leaf. Eight teeth give two 256-entry tables
and 48 rounds. There are no Merkle openings. The script handles the
identity, equal points and inverse points and requires a finite output
with the signed x and even y. [Public tables](comb_tables.py)

| Direct verifier | Script bytes | Argument bytes | Annex bytes | VM work | Weight | Spends/block |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Affine, 6 teeth, witnessed slopes | 13,271 | 9,120 | 120,577 | 142,495 | 143,427 | 27 |
| Affine, 8 teeth, witnessed slopes | 51,339 | 6,912 | 60,480 | 118,851 | 119,179 | 33 |
| Jacobian, 8 teeth, signature and affine y | 93,269 | 144 | 151,041 | 244,550 | 244,878 | 16 |
| Jacobian, 8 teeth, signature only | 93,633 | 96 | 205,058 | 298,883 | 299,211 | 13 |

The affine verifier consumes a 48-byte slope for each ordinary chord
or tangent and checks its defining equation. The signed 8-tooth example
uses 142 slopes. The Jacobian verifier computes every group operation
from the signature and funding key. It checks $Z \ne 0$ and
$X=rZ^2$. To inspect affine y without a hint, it computes $Z^{p-2}$
with modular multiplication. Supplying the 48-byte canonical even y
allows the script to check $Y=yZ^3$ directly and saves 408 modular
products on these two signed examples. Of the 93,633 program bytes in
the signature-only verifier, 50,496 encode table points and their
instructions. The 96-byte argument stream therefore coexists with a
large program and a larger annex. All annex and work figures describe
the recorded signatures. [Affine verifier](affine.py) · [Jacobian verifier](projective.py)

## Native arithmetic measurements

On an Apple M4 using OpenSSL 3.6.2 and Clang 21.1.8 with `-O3`,
two runs measured the following median times per operation. Each run
took nine samples after warmup. Multiplication includes modular
reduction. Each call imports both inputs and the modulus, enforces
canonical ranges, and exports the fixed-width answer. BIGNUM scratch
storage is reused. No modulus is precomputed. [Benchmark source](bench_modular.c)

| Kernel | Calls per sample | Median, run 1 | Median, run 2 |
| --- | ---: | ---: | ---: |
| One SHA-256 compression | 1,000,000 | 30.0 ns | 23.9 ns |
| 48-byte Finney subtraction | 250,000 | 261 ns | 184 ns |
| 48-byte Finney multiplication | 250,000 | 634 ns | 454 ns |
| 520-byte subtraction, alternating among 32 odd moduli | 50,000 | 2.98 µs | 2.28 µs |
| 520-byte multiplication, same odd moduli | 10,000 | 23.47 µs | 17.65 µs |
| 520-byte subtraction, alternating among 32 even moduli | 50,000 | 2.95 µs | 2.27 µs |
| 520-byte multiplication, same even moduli | 10,000 | 23.77 µs | 17.28 µs |

A 48-byte multiplication took the time of 19–21 SHA-256 compressions
within each run. The experimental tariff charges 132 units beyond
dispatch. These native kernel timings give a reason to examine that
price. Setting a consensus tariff also requires measurements of other
architectures, operand distributions, and complete VM execution. All
the signed comparisons above use the original tariff.

With OpenSSL available through `pkg-config`, the native benchmark can
be run independently of the Python experiment.

```sh
cc -std=c11 -O3 bip-pq-suite/studies/finney-modular/bench_modular.c \
    $(pkg-config --cflags --libs libcrypto) -o /tmp/finney-modular-bench
/tmp/finney-modular-bench
```

## Replay

The archived receipts use the original `50 + W` starting allowance.
Create a disposable worktree at the recorded base before applying the patch.
The runner derives the funding key, validates the independent signature,
executes the VM, and compares all the fields in the recorded receipt.
Add `--generate` to sign again and choose the annex from the measured
work. The 16-bit lookup reconstructs over three million table entries
during setup and again when producing its openings. [Receipts](receipts.json)

```sh
git worktree add --detach ../bips-modular-replay 28d42a167b044a2a407120a55be6f814b40c22d6
cd ../bips-modular-replay
git apply bip-pq-suite/studies/finney-modular/vm.patch
export PYTHONPATH="$PWD/bip-pq-suite/demo"
python3 -B bip-pq-suite/studies/finney-modular/run.py signed18
python3 -B bip-pq-suite/studies/finney-modular/run.py lanes4
python3 -B bip-pq-suite/studies/finney-modular/run.py affine8
python3 -B bip-pq-suite/studies/finney-modular/run.py projective
python3 -B -m unittest discover -s bip-pq-suite/studies/finney-modular
```
