```
  BIP: ?
  Layer: Consensus (soft fork)
  Title: Curve Selection and X-Only Schnorr Verification in Register Script
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: 360
```

## Abstract

This proposal defines two instructions for P2MR Register Script. `LOADCURVE`
selects a named curve or a committed set of explicit parameters.
`BIP340SCHNORR` checks an x-only signature on the selected curve over a
32-byte message. The initial assignments are secp256k1 and NIST P-521.
A fixed-key P-521 spend needs an 83-byte program and a 132-byte signature.

## Copyright

This document is licensed under BSD-3-Clause.

## Motivation

A program can use `SIGHASH` to obtain a transaction digest or supply a
message computed within the program. A single signature instruction lets
a validator decompress the key once and use joint scalar multiplication.
Naming common curves lets the work schedule account for specialized
implementations. Explicit parameters let authors select another curve
without allocating a registry entry. [Signed implementation comparisons](studies/custom-curve/README.md)

## Specification

These instructions execute in the declared-deque Register Script leaf (`0xda`). All
bytecode below is hexadecimal. Scalar source selectors, destination
encoding, CompactSize, booleans and dispatch charges follow the base BIP.
[Register Script](register-script.md#encoding-and-operands)

| Instruction | Wire encoding |
| --- | --- |
| Load a registered curve | `b0 23 00 CompactSize(id)` |
| Load explicit parameters | `b0 23 w p a b Gx Gy n` |
| `BIP340SCHNORR key signature message` | `bD 24 key signature message` |

Each input starts with its own curve register `C` holding registry ID 1.
Only an executed load replaces it. Its value persists across conditionals
and loop iterations, including across routine calls. The three signature operands are scalar source
selectors. The header destination receives the boolean result.

### Load and structural scan

For a numbered load, parse a minimally encoded unsigned 64-bit
CompactSize. During the pre-execution scan, an unassigned ID immediately
succeeds the leaf when encountered in main, including in an unselected branch or a loop body.
Every routine definition must pass its own structural scan. A success
marker, including an unassigned curve ID, invalidates a routine definition.
A malformed CompactSize encountered before a success marker fails.
An executed load of an assigned ID selects that entry and its charge.
The complete headers `b1 23` through `bf 23` are themselves success
markers. Wallets must treat reserved encodings and IDs as unavailable.
The host still authenticates the selected leaf and enforces its outer
witness rules. [Structural scan](register-script.md#scan-for-success)

For an explicit load the width byte `w` is nonzero. The scanner
consumes exactly `6w` bytes without interpreting any of them. A field
extending beyond its enclosing body fails the scan. On execution,
require width 1 through 66 and interpret the six fields in the order
shown, as unsigned big-endian integers of exactly that width. Require
the following before installing the explicit domain.

- The first byte of the modulus is nonzero, and $p$ is odd and at least 5.
- $n$ is at least 2. Each of $a,b,G_x,G_y$ is strictly less than $p$.
- $G_y^2 = G_x^3 + aG_x + b \pmod p$.

An invalid descriptor fails execution. A valid explicit descriptor always
selects the explicit tariff, including a byte-for-byte encoding of a
registered domain. Composite moduli and singular equations are permitted.
The integer $n$ bounds the response and defines challenge reduction.

### Registry and work

The six integers for IDs 0 and 1 are the field prime, curve coefficients,
affine coordinates of the specified base point and its order in SEC 2,
version 2.0, sections 2.4.1 and 2.6.1, respectively. Implementations may
cache these domains. Each input receives the general Register Script
balance of `656 + 4W`, where `W` is the serialized input witness size.
The table includes the one-unit instruction dispatch. Initializing `C`
costs zero. Let $k=\lceil w/8\rceil$ and $l=\lceil w/4\rceil$.
[SEC 2 domain parameters](https://www.secg.org/sec2-v2.pdf) · [Exact registry constants](demo/curves/curve_registry.py)

| Selection | Coordinate width | Load work | Signature check work |
| --- | ---: | ---: | ---: |
| ID 0, secp256k1 | 32 | 1 | 200 |
| ID 1 or initial selection, secp521r1 (NIST P-521) | 66 | 1 for explicit ID selection | 3,000 |
| Explicit descriptor | $w$ | $1+\lceil(1+6w)/8\rceil+4k^2$ | $\max(1+(10w+4)k^2, 200+w(50+4l^2))$ |

Charge for the explicit load before checking the generator equation.
Charge for verification after checking operand lengths and before any
key lift, challenge hashing or point arithmetic. Insufficient balance
fails the input. Each execution pays its full charge, including checks
that return false. The assigned tariff applies across validator backends.

### Signature verification

Let $w$ be the selected coordinate width. Require a $w$-byte key, a
$2w$-byte signature and a 32-byte message. An incorrect operand length
fails the input. For well-framed operands the following procedure returns
false on any failed check. Integers and coordinates use unsigned
big-endian encoding. Retain leading zero bytes when hashing.

1. Parse the key as $x$ and split the signature into two equal-width
   fields, $r$ and $s$. Require $x<p$, $r<p$, $s<n$ and $p\equiv3\pmod4$.
2. Set $c=(x^3+ax+b)\bmod p$ and $y=c^{(p+1)/4}\bmod p$. Require
   $y^2\bmod p=c$. If $y$ is odd, replace it with $p-y$. Set $P=(x,y)$.
3. Set `X = r_bytes || key_bytes || message`. Start with
   `TaggedHash("BIP0340/challenge", X)`. Until at least $w$ bytes are
   available, append `TaggedHash("RegisterScript/BIP340SCHNORR/expand", u8(i) || X)`
   for successive one-byte indices starting at 1. Interpret the first $w$
   bytes as an unsigned integer and reduce modulo $n$ to obtain $e$.
   For a tag's ASCII bytes $t$, tagged hashing is SHA256 of
   `SHA256(t) || SHA256(t) || payload`.
4. Compute $R=[s]G+[e](-P)$ as specified below. Return true if and only
   if $R$ has finite affine coordinates, its x coordinate equals $r$, and
   its y coordinate is even.

For ID 0 this is BIP 340 verification for a 32-byte message. The wider
challenge is a Register Script extension. For transaction authorization,
the script selects its hash type with `SIGHASH`, passes the resulting
32-byte digest to `BIP340SCHNORR`, and enforces the result. The
signature consists of the fixed-width `r || s` fields. [BIP 340 verification](https://github.com/bitcoin/bips/blob/master/bip-0340.mediawiki#verification) · [Signed Register Script example](register-script.md#transaction-signatures)

### Explicit point arithmetic

Use Jacobian triples $(X,Y,Z)$ with coordinates reduced modulo $p$.
Every result with $Z=0$ is the canonical identity $(0,1,0)$. Lift an
affine pair as $(x,y,1)$. All arithmetic and all zero tests in the
following routines are modulo $p$.

For doubling, return the identity if $Z=0$. Otherwise set
$S=4XY^2$, $M=3X^2+aZ^4$, $X'=M^2-2S$ and return
$(X',M(S-X')-8Y^4,2YZ)$.

For addition, if either operand is the identity return the other.
For triples indexed 1 and 2 set $U_1=X_1Z_2^2$, $U_2=X_2Z_1^2$,
$S_1=Y_1Z_2^3$, $S_2=Y_2Z_1^3$, $H=U_2-U_1$ and $r=S_2-S_1$.

- If $H=0$ and $r=0$, return the double of the first operand.
- If $H=0$ and $r\ne0$, return the identity.
- Otherwise set $V=U_1H^2$, $J=H^3$, $X'=r^2-J-2V$ and return
  $(X',r(V-X')-S_1J,Z_1Z_2H)$.

Compute $[s]G+[e]D$ for affine $D=-P$ by preparing the ordered table
$(\mathcal O,D,G,G+D)$. Starting from the identity, scan both unsigned
scalars from the most significant bit to the least, left-padding the
shorter scalar with zeros. Double the accumulator, then add the table
entry indexed by $2s_i+e_i$. The finite result has affine coordinates
$(XZ^{-2},YZ^{-3})$. Reject the signature if the result is the identity
or $Z$ has no inverse modulo $p$.

For a composite modulus, different addition schedules or projective
scalings can select different branches or yield a noninvertible final
denominator. The formulas, branch order and scalar schedule above
therefore define observable results.

## Rationale and security considerations

The named-curve tariffs reflect measurements of the specialized backends.
The explicit signature tariff reflects the scalar width and the number of
limbs in a modular product. The default P-521 fixture declares a 763 CU contribution in its program.
The 4,000,000 CU block limit permits at most 16,000,000 executed ticks. The timing study measured
repeated operations on one Apple M4.
[Pricing study](studies/pricing/README.md) · [Block limits](validation-dos-audit.md#block-limits-and-pricing)

The explicit checks establish a deterministic verification result. They
do not certify the field, the generator's order or the security of the
signature scheme. A funder choosing explicit parameters is responsible
for those properties. Named curves provide classical discrete-log
security. Applications requiring post-quantum security must evaluate
every authorization path in the spending policy.

## Backward compatibility and deployment

This draft and the base Register Script draft specify one new P2MR leaf
version. Future assignments may restrict a reserved curve ID by soft fork.
Changing an already assigned tariff or increasing an active starting
allowance requires separate consensus analysis. [Deployment](register-script.md#backward-compatibility-and-deployment)

## Verification

Lean checks the source-linked `LOADCURVE` and `BIP340SCHNORR`
handlers against the VM rules, including operand lengths, work debits,
curve selection, and destination writes. The handler proof assumes
the host curve provider satisfies its contract. The native adapter
proof checks how the verifier routes a request and leaves the
signature equation verdict to the selected backend.
[C handler proofs](lean/RegScript/CSourceCurves.lean) ·
[Native provider contract](lean/README.md#curve-provider-assumption)

The extracted arithmetic proofs cover explicit-domain descriptors
with one- through four-byte fields, P-521 coordinate range and
even-y selection, and individual Montgomery limb operations. Wider
domain and signature verdicts rely on the native drivers and their
differential tests.
[Fixed-width curve extraction](lean/README.md#fixed-width-curve-extraction)

## Reference implementation and test vectors

| Signed depth-one spend | Program bytes | Signature bytes | Ticks spent | Contribution, CU | Transaction weight |
| --- | ---: | ---: | ---: | ---: | ---: |
| secp256k1, ID 0 | 53 | 64 | 242 | 318 (default) | 532 WU |
| secp256k1, explicit parameters | 246 | 64 | 10,147 | 2,537 | 725 WU |
| P-521, initial selection | 85 | 132 | 3,050 | 763 | 632 WU |
| P-521, ID 1 | 89 | 132 | 3,052 | 763 | 636 WU |
| P-521, explicit parameters | 485 | 132 | 80,271 | 20,068 | 1,034 WU |
| Finney-384, explicit parameters | 358 | 96 | 30,511 | 7,628 | 871 WU |

Each program declares zero banks and zero routines. The named secp256k1
spend uses the default contribution. The other five commit their compute
in the directory. All six omit the annex. The initial P-521 example
has a 254-byte witness and leaves two ticks from its 763 CU reservation.
From `demo`, run
`python3 -B -m curves.run default-p521` to sign the current depth-one
self-transfer and replay its signature, transaction digest, program and
witness. The same generator supplies all six signed browser examples.
[Curve spend runner](demo/curves/run.py) · [Browser examples](web/wasm/policy_samples.py) · [Reference verifier](demo/curves/schnorr.py)

For the historical `0xe8` calibration, run
`python3 -B -m curves.run default-p521 --flat-pricing`. Its 81-byte
program and 596-byte witness produced the original timing and funding
controls. Replay the published pricing receipts with this flag.
[Named and default pricing receipts](demo/curves/named_receipts.json) · [Explicit pricing receipts](demo/curves/receipts.json) · [Pricing study](studies/custom-curve/README.md#reproduction)
