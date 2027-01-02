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

One Schnorr instruction can check signatures on secp256k1, NIST P-521,
or a curve whose parameters appear in the committed program. The check
takes the public key’s x-coordinate and a 32-byte message. The fixed-key
P-521 example uses a 78-byte program and a 132-byte signature. It costs
3,047 ticks with the initial curve. The same check with explicit P-521
parameters costs 80,268 ticks under the generic arithmetic tariff.

## Copyright

This document is licensed under BSD-3-Clause.

## Motivation

Putting the point operations in one instruction lets a node recover the
public point once and compute both scalar products together. `LOADCURVE`
selects the domain for `BIP340SCHNORRVERIFY`. Named curves can use specialized
backends and work charges. For explicit parameters, nodes must agree on
the arithmetic even when those parameters fail to define a secure
curve. A program can verify a transaction digest from `SIGHASH` or pass
in a 32-byte message it computed itself.
[`SIGHASH` specification](register-script.md#op-sighash) ·
[Signed implementation comparisons](studies/custom-curve/README.md)

## Specification

These instructions execute in the declared-deque Register Script leaf (`0xda`). All
bytecode below is hexadecimal. Scalar source selectors, destination
encoding, CompactSize, booleans and dispatch charges follow the base BIP.
[Register Script](register-script.md#encoding-and-operands)

| Instruction | Wire encoding |
| --- | --- |
| Load a registered curve | `55 00 CompactSize(id)` |
| Load explicit parameters | `55 w p a b Gx Gy n` |
| `BIP340SCHNORRVERIFY expected key signature message`, all three sources in registers | `54 EK SM` |
| `BIP340SCHNORRVERIFY expected key signature message`, at least one other source | `bE 24 key signature message` |

Each input starts with its own curve register `C` holding registry ID 1.
Only an executed load replaces it. Its value persists across conditionals
and loop iterations, including across routine calls.

The scanner consumes the two operand bytes following `54` or the three
scalar selectors following `bE 24`. On execution, the short form requires
each of the key, signature and message nibbles `K`, `S` and `M` to name
a register in `0` through `e`. The long form fails if all three selectors
name registers. For example, `BIP340SCHNORRVERIFY 1 r0 r1 r2` encodes as
`54 f0 12`.

In both forms, nibble `E` specifies the expected verification result.
Values `0` through `d` read registers `r0` through
`r13`. Values `e` and `f` stand for literal `0` and `1`, respectively.
Require exactly `word(1)` for a valid signature or `word(0)` for an
invalid one. Any other value or length fails. The check writes no result.

### Load and structural scan

For a numbered load, read an unsigned 64-bit CompactSize in its shortest
encoding. An unassigned ID is a `SUCCESS` marker. When the scan finds
one in a routine or main, it accepts the whole leaf immediately, even
in an unused routine, an unselected branch or a loop body. Reject a
malformed CompactSize when the scan reaches it.
An executed load of an assigned ID selects that entry and its charge.
Wallets must treat reserved encodings and IDs as unavailable.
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
cache these domains. Charge the executing input’s allowance.
The values below are in ticks and include the one-tick instruction
charge. The initial value of `C` costs zero ticks.
Let $k=\lceil w/8\rceil$ and $l=\lceil w/4\rceil$.
[Work accounting](register-script.md#work-accounting) ·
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
with a negative verdict. The assigned tariff applies across validator backends.

### Signature verification

Let $w$ be the selected coordinate width. Require a $w$-byte key, a
$2w$-byte signature and a 32-byte message. An incorrect operand length
fails the input even when the expectation is zero. If the signature
service cannot complete the check, abort validation without a consensus
verdict. A service failure can never satisfy an expectation of zero.
For well-framed operands the following procedure returns false on any
failed check. Integers and coordinates use unsigned big-endian encoding.
Retain leading zero bytes when hashing.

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
32-byte digest to `BIP340SCHNORRVERIFY` and requires `1`. The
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
limbs in a modular product. The default P-521 fixture declares 762 CU.
The 4,000,000 WU effective block limit permits at most 16,000,000 executed ticks. The timing study measured
repeated operations on one Apple M4.
[Pricing study](studies/pricing/README.md) · [Block limits](validation-dos-audit.md#block-limits-and-pricing)

The explicit checks make every node return the same result for the same
parameters. A wallet choosing those parameters is responsible for
checking the field, the generator’s order, and the signature scheme’s
security. The registered curves rely on discrete-log hardness against
classical attackers. For a post-quantum policy, assess every spending path.

## Backward compatibility and deployment

This draft and the base Register Script draft specify one new P2MR leaf
version. Future assignments may restrict a reserved curve ID by soft fork.
Changing an already assigned tariff or increasing an active starting
allowance requires separate consensus analysis. [Deployment](register-script.md#backward-compatibility-and-deployment)

## Verification

The linked interpreter and proofs use the `55` load header above.
Lean checks those `LOADCURVE` and `BIP340SCHNORRVERIFY` handlers against
the corresponding VM rules, including operand lengths, work debits,
curve selection and the expectation comparison. The handler proof assumes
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

These figures use the raw program in each signed depth-one witness.

| Depth-one spend | Program bytes | Signature bytes | Ticks spent | Allowance, CU | Physical weight | Effective weight |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| secp256k1, ID 0 | 45 | 64 | 239 | 310 (default) | 524 WU | 524 WU |
| secp256k1, explicit parameters | 238 | 64 | 10,144 | 2,536 | 717 WU | 2,750 WU |
| P-521, initial selection | 78 | 132 | 3,047 | 762 | 625 WU | 976 WU |
| P-521, ID 1 | 81 | 132 | 3,049 | 763 | 628 WU | 977 WU |
| P-521, explicit parameters | 477 | 132 | 80,268 | 20,067 | 1,026 WU | 20,281 WU |
| Finney-384, explicit parameters | 350 | 96 | 30,508 | 7,627 | 863 WU | 7,841 WU |

Each program uses the default memory layout and declares no routines.
The named secp256k1 spend uses the default allowance. The other
five commit their compute in the directory. All six omit the annex.
The initial P-521 example has a 247-byte witness and leaves one tick
from its 762 CU allowance. Its base is 411 WU, so it adds 351 WU to
the physical transaction weight. [Work accounting](register-script.md#work-accounting)

The signed browser examples and the spend runner use the same
`0xda` programs. From `demo`, run `python3 -B -m curves.run default-p521`
to sign and replay the self-transfer with the initial curve. Run
`python3 -B -m curves.run named-p521` to select the same curve with
`55 00 01`. The extra instruction changes the TapLeaf hash and
requires a new signature.
[Curve spend runner](demo/curves/run.py) · [Browser examples](web/wasm/policy_samples.py) · [Reference verifier](demo/curves/schnorr.py)

For the historical `0xe8` calibration, run
`python3 -B -m curves.run default-p521 --flat-pricing`. Its 81-byte
program and 596-byte witness produced the original timing and funding
controls. Replay the published pricing receipts with this flag.
[Named and default pricing receipts](demo/curves/named_receipts.json) · [Explicit pricing receipts](demo/curves/receipts.json) · [Pricing study](studies/custom-curve/README.md#reproduction)
