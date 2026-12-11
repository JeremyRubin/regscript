# Finney-384 Schnorr with tagged SHA-256 in Register Script

A 96-byte Schnorr signature on the Finney-384 curve authorizes a P2MR
self-transfer using a pair of tagged SHA-256 hashes. The signed
transaction weighs 130,788 WU without an annex. Thirty transactions of
that size fit in a block. The curve, x-only key encoding and verification
equation come from the upstream classical signature scheme. This
experiment changes the hash used by the signer and verifier.
[Signed fixture](../demo/vectors/finney384_spend.json) ·
[Upstream Schnorr scheme at the tested revision](https://github.com/Roasbeef/finneycurves/blob/41a059df945280752bc9578a394bfcdfa5e3d534/schnorr.go)

## Measured spend

The current signer produces an 86,427-byte verifier and a 43,940-byte
witness stream. It needs no annex. The program reads 64-bit field limbs
directly with big-endian slices and widens carry predicates before adding
them to a word. Its 49 affine additions occupy 82,467 bytes, or 95.4%
of the verifier.

| Current signed self-transfer | Measurement |
| --- | ---: |
| Serialized input witness | 130,410 B |
| Complete transaction | 130,506 B |
| Transaction weight | 130,788 WU |
| Dispatched instructions | 147,718 |
| Work spent / available | 260,394 / 522,296 |

The six-limb verifier previously occupied 117,487 bytes. Its signed vector
included a 218,801-byte annex selected under an earlier work tariff.
The bytecode saving is 31,060 bytes. The transaction-weight change also
reflects the funding tariff and a fresh signature over the new leaf.
[Transaction generator and replay](../demo/finney_spend.py) ·
[Budget and signature-binding tests](../demo/test_finney_spend.py) ·
[Current work accounting](../register-script.md#work-accounting)

### Historical compiler and tariff comparisons

The spends use the same 48-byte x-only key, 96-byte signature format
and 16-bit lookup windows. The middle two use the same 24-bit field
limbs under the 64-bit VM. Revisions `eebd1da0`, `94946f18` and
`c99c440b` reproduce the first three columns.

| Quantity | Four-byte arithmetic, SHA-384 | 24-bit limbs, SHA-384 | 24-bit limbs, SHA-256 pair | Six 64-bit limbs, SHA-256 pair |
| --- | ---: | ---: | ---: | ---: |
| Encoded verifier | 2,801,249 B | 589,108 B | 303,589 B | 117,487 B |
| Witness stream, including signature and proofs | 141,355 B | 43,940 B | 43,940 B | 43,940 B |
| Annex including marker | 377,593 B | 673,985 B | 275,739 B | 218,801 B |
| Serialized input witness | 3,320,833 B | 1,307,262 B | 623,497 B | 380,276 B |
| Complete transaction | 3,320,929 B | 1,307,358 B | 623,593 B | 380,372 B |
| Transaction weight | 3,321,211 WU | 1,307,640 WU | 623,875 WU | 380,654 WU |
| Dispatched instructions | 2,169,084 | 778,681 | 357,613 | 195,720 |
| Work spent / available | 3,317,906 / 3,320,883 | 1,306,292 / 1,307,312 | 622,528 / 623,547 | 379,309 / 380,847 |
| Transactions of this weight per 4,000,000-WU block | 1 | 3 | 6 | 10 |

Switching the hash reduced transaction weight by 52.3%. Changing the
field multiplication then reduced it another 39.0%. The work
allowance used for the six-limb measurement was 571 plus serialized
input witness bytes. The first three columns use their original framing
and tariffs. The
historical six-limb spend retained its signed annex and used one stream element. Re-signing the transaction
without the annex produced a valid Schnorr signature and a matching proof
that exhausted the input budget at that tariff. The annex is part of the signature
digest, so the generator signs again after choosing its length. Its
1,538 spare work units apply to this signature. Annex size and work
in the table are measurements for these signed transactions.
[Transaction generator and replay](../demo/finney_spend.py) ·
[Budget and signature-binding tests](../demo/test_finney_spend.py) ·
[Current work accounting](../register-script.md#work-accounting)

## What the leaf verifies

The funding key is the 48-byte big-endian x coordinate of the even-y
point $P$ on $y^2=x^3+7$ over the prime field of order
$p=2^{384}-225114369$. A signature encodes two 48-byte big-endian
integers, $r$ and $s$. The leaf checks $s<n$, where $n$ is the
prime group order. It obtains the 32-byte transaction message with
`SIGHASH_DEFAULT`. Define the following functions on byte strings,
where tag components are ASCII, `||` denotes concatenation and
`[:16]` selects the first 16 bytes of a digest.

```text
tag(role, i) = ASCII("P2MR/Finney384-SHA256x2/v1/" || role || "/" || i)
T(tag, x)    = SHA256(SHA256(tag) || SHA256(tag) || x)
H(role, x)   = T(tag(role, "1"), x) || T(tag(role, "2"), x)[:16]
x            = BE48(r) || BE48(P.x) || message
e            = int_big_endian(H("challenge", x)) mod n
```

Both branches hash all 128 bytes of the challenge transcript. The
verifier checks that
$R=[s]G-[e]P$ is finite, has canonical x coordinate $r$, and has
even y. Using the full digest as the scalar $e$ gives the same point
as reducing it modulo $n$.

The signer uses the role tags `aux` and `nonce` in the same 48-byte
function. Choose the secret scalar $d$ for which $[d]G$ has even y,
and mask `BE48(d)` by XOR with `H("aux", aux48)`. The nonce scalar
is `int_big_endian(H("nonce", masked_secret || BE48(P.x) || message)) mod n`;
a zero result fails. Negate the nonce modulo $n$ if its point has odd
y. The response is $s=(k+ed)\bmod n$ using the resulting even-y nonce.
These new nonce tags separate deterministic signing from the earlier
SHA-384 profile even when a key, message and auxiliary input are reused.
The reference signer and a Go signer adapted to the same six tags
reproduced the published signature byte for byte.
[Reference curve and signer](../demo/finney384.py) ·
[Register challenge and test vectors](../demo/test_finney384.py) ·
[BIP 340 tagged-hash rationale](https://bips.dev/340/#tagged-hashes)

The 48-byte challenge supplies a full-width scalar for this group.
The transaction commitment remains the 32-byte TapSighash. A collision
in that digest would give both transactions the same message under
either signature profile. A concrete security bound for the full
SHA-256 pair profile remains open.
[Transaction digest construction](../register-script.md#transaction-signatures)

The output commits to 48 window roots derived solely from the public
key. For each of the 24 response windows and 24 challenge windows, the
table has 65,536 finite points. Entry $d$ is $[d+1]A$ for that
window's base $A$, starting from $G$ or $-P$ and advancing by a
factor of $2^{16}$ per window. The one-point bias gives zero digits an
ordinary finite opening. The VM extracts each digit from the signature
or its computed digest, then authenticates the selected affine point
against the corresponding root with `PATH`. Funding software must
derive the roots from the intended key. The construction relies on the
binding of these SHA-256 commitments. A validator checks 48 paths of
depth 16 plus one path of depth eight, independent of the 3,145,728
window entries computed during setup.
[Table construction, compiler and prover](../demo/finney_register.py)

A separate 256-entry table commits to pairs $(B,-(B+C))$ where
$B=jG$ for $1\le j\le256$ and $C$ is the sum of all window
bases. The entry with an infinite correction, if present, is empty.
The prover starts at $B$, adds the biased points, then adds
the correction. Both the starting offset and the window biases cancel.
This lets the verifier use just the finite, distinct-x affine addition
formula. At each window, at most two starting offsets cause equal input
x coordinates. For a finite final result, at most two more offsets
give an infinite correction or an exceptional last addition. The 256
choices therefore cover every valid signature at either tested window
width, including one with zero digits.

For each addition the prover supplies a slope, proposed coordinates,
and three quotients. The script checks the modular equations
`m(x2 − x1) = y2 − y1`, `m² = x1 + x2 + x3`, and
`m(x1 − x3) = y1 + y3`. It requires distinct input x coordinates and
canonical output coordinates. Starting with
the authenticated curve points, these checks establish each intermediate
point and the final nonce. The transaction exercises the ordinary VM
entry point and the replay explicitly checks for reserved success markers.
[Affine addition](../demo/finney_field.py) ·
[Field products](../demo/finney_mul.py)

### Using the 64-bit arithmetic

Two nested `REPEAT 6` loops multiply six 64-bit limbs by six.
Each cell computes `t = x[i] * y[j] + accumulator[i] + carry`, emits
the low word, and propagates its high word. With $B=2^{64}$ the largest
possible cell value is $(B-1)^2+2(B-1)=B^2-1$. The high half therefore
fits in one word. The script flips bit 63 in the accumulator's
representation so that signed `LT` detects each unsigned carry. After
one row the lowest result word is final and the other six words feed
the next row. Each field product executes 36 full word products.

The verifier checks the resulting twelve words against the field
equation and the prover's quotient using 32-bit digits. For a signed
coordinate difference it incorporates the borrow across $2^{384}$ into
the quotient equation. The final division check uses a fixed carry bias
of $2^{28}$. Even with arbitrary 49-byte quotients its column sums are
positive and below $2^{61}$. Multiplying by $2^{32}$ tests divisibility
and produces the next carry. The initial and final biased carries must
agree. Each addition takes 195 proof bytes for one 48-byte slope and
three 49-byte quotients.

## Where the space goes

The challenge compiles to seven instructions and 143 bytes, including
the embedded public key and tag digests. It costs 68 work units including
`SIGHASH_DEFAULT`. Each `HASH` covers a 64-byte tag prefix and the full
128-byte transcript, for eight SHA-256 compression blocks across the two
calls. The SHA-384 challenge previously occupied 285,662 program bytes
and cost 683,823 units. In the historical six-limb implementation, the 49 affine point additions accounted for
112,406 bytes, or 95.7% of the verifier. Each addition took 2,294
encoded bytes, down from 6,092. The current fixed-word addition takes 1,683 bytes. [Carry and instruction experiments](finney-carries.md)

Eight-bit windows reduce each public table to 256 entries and require
97 additions. The four-byte arithmetic version exceeded both physical
limits. With 64-bit arithmetic and SHA-384 this layout cost 1,914,195 WU.
With the SHA-256 pair, moving from 24-bit to 64-bit limbs reduced
transaction weight from 1,230,441 to 749,311 WU. The 230,959-byte
program, 62,516-byte stream and 455,150-byte annex fund 747,978 work
units of execution. Five transactions of that size fit in a block.

## Replay

From the repository root, run the following command. It reconstructs
the public tables, program and witness from the compact fixture, then
checks the wtxid, witness hash and VM counters. Add `--generate` to
sign from the public fixture secret and calculate the annex again. Add
`--generate --window-bits 8` to measure eight-bit windows with the current compiler and tariff.

```sh
python3 -B demo/finney_spend.py
```
