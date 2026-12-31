```
  BIP: ?
  Layer: Applications
  Title: Layered-Ring Signatures for P2MR
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: 360
```

## Abstract

A **2,526-byte** signature opens a route through a ring of hash chains
and proves that the ring belongs to a single public key. Two tall
Winternitz trees keep that proof short. Rebuilding them from the secret
costs over 94 million chain rounds per signature. At depth one, the
**3,140-byte** witness funds every valid route without an annex. A
safe signing limit for the proposed profile remains open.
[Register Script](register-script.md)

## Copyright

This document is licensed under BSD-3-Clause.

## Motivation

One layered ring is a few-time key. Its signatures reveal parts of the
same graph, so repeated openings can expose enough states to compute
another one. The two upper trees commit to `2^33` rings and let the
transaction challenge select one. Only two Winternitz signatures are
needed to connect the selected ring to the public root.
[Layered-ring construction](https://github.com/bramcohen/layered-ring-hash-signatures/blob/a7f50dd6cb7350d2795037260483747396971be1/paper/ring-fts.tex) ·
[Measured tradeoffs](studies/layered-ring.md)

## Specification

### Encodings and keys

`H` is SHA-256. `H16` and `PRF16(K, x)` take the first 16 bytes of
`H(x)` and `HMAC-SHA256(K, x)` respectively. The operator `||`
concatenates bytes. In hash preimages, a two-digit hexadecimal literal
denotes one byte. Quoted strings denote ASCII bytes. `BE(w, x)` and
`LE(w, x)` encode an unsigned integer in exactly `w` bytes. `SN(x)`
is the minimal ScriptNum encoding of a nonnegative integer, with zero
encoded as the empty string. All node values are 16 bytes.

Define `advance(P, X, a, b)` to start with `v = X` and apply
`v = H16(P || BE(1, j) || v)` for `j = a, …, b − 1` in that order.
It returns `v` and requires `0 ≤ a ≤ b`.

A signer chooses a secret 32-byte master `K` and two public 16-byte
seeds `S` (ring) and `U` (upper tree). Use cryptographically random
key material. A master MUST be dedicated to this parameter set and
one fixed pair of public seeds. The 48-byte public key is
`S || U || Q`, where `Q` is the root of the height-16 top tree
defined below. Derive the ring secret master and public domain as follows.

```text
Kring = HMAC-SHA256(K, "LR8/bottom-master/v1")
B     = H16("Bitcoin/P2MR/LayeredRing/bottom/v1" || 00 || S)
```

For a binary Merkle tree of height `d`, prefix `P` and coordinate
width `w`, number the leaves from zero. A parent at height `t`
above the leaves and index `i` is

```text
H16(P || BE(w, t) || BE(w, i) || left || right)
```

An authentication path supplies one sibling at each height in
bottom-up order. To fold the path from index `i`, use successive
parent heights `t = 1, …, d`. Take the current node as the left
child if `i` is even and the right child otherwise, replace `i`
with `floor(i/2)`, and hash at parent height `t` and index `i`.

### Transaction challenge

Let `M` be the 32-byte Register Script `SIGHASH_DEFAULT` digest for
the spending input, the committed program, the unset code separator position
`0xffffffff` and the transaction's annex if present. The signer
sets `R = PRF16(K, "LR8/randomizer/v1" || M)`. It searches unsigned
counters `c` from zero through `2^32 − 1` until the following digest
is accepted. Counter exhaustion fails signing.

```text
D = H("LR8/challenge/v1" || S || R || BE(4, c) || M)
```

The verifier recomputes `D` from the supplied `R` and four counter
bytes. Let `bits(i, n)` read `n` bits of `D` starting at zero-based
offset `i`, most significant bit first. Decode the following fields.

| Field | Rule |
| --- | --- |
| Retry value | Interpret the first four bytes of `D` as an unsigned **little-endian** integer and require it to be strictly less than 213,526,732. |
| Bottom-key position `p` | `bits(32, 33)`. |
| Top ring index `s` | `bits(65, 8) + 256 × bits(73, 6)`. Require `s < 16,381`. |
| Directions `b[h]` | `bits(79 + h, 1)` for `h = 0 … 43`, in verification order from the terminal to the top. |
| Depths `q[0 … 44]` | Read nine 10-bit blocks from bit 123 in order, using the rule below. |

For block `i`, let `a = bits(123 + 10i, 5)` and
`b = bits(128 + 10i, 5)`. Require both to be below 25. Its first
four depths are `floor(a/5), a mod 5, floor(b/5), b mod 5`. The fifth
is eight minus their sum. Require the fifth to be in `0 … 4`
and append the five depths in this order. Bits 213 through 255 are
unused. Any failed requirement rejects the challenge.

### Ring key and opening

Let `m = 16,381`, `C = B || BE(5, p)`, and
`o[h] = 2^(h − 43) mod m` for `h = 0 … 43`, with negative powers
computed using the modular inverse. All ring indices are in
`0 … m − 1`. For each index `j`, the terminal secret, terminal
chain prefix and initial node are

```text
X[j]    = PRF16(Kring, 00 || C || SN(j))
T[j]    = 01 || C || SN(j)
N[0,j]  = H16(02 || C || SN(j) || advance(T[j], X[j], 0, 4))
```

For increasing `h = 0 … 43`, compute all endpoints at height `h`
and then the ring nodes one height above them.

```text
A[h,j]   = 03 || C || BE(1, h) || SN(j)
E[h,j]   = advance(A[h,j], N[h,j], 0, 4)
N[h+1,j] = H16(04 || C || BE(1, h) || SN(j) ||
               E[h,j] || E[h,(j+o[h]) mod m])
```

The leaves of the height-14 ring authentication tree are `N[44,j]`
for `j < m` and `H16(06 || C || SN(j))` for the three indices
`m … 16,383`. Use Merkle prefix `05 || C` and coordinate width 2.
The root is the child authenticated by the first Winternitz layer.

To sign, set `j[44] = s`. For descending `h = 43 … 0`, set
`j[h] = (j[h+1] + b[h] × o[h]) mod m`. The other child at that
height has index `k[h] = (j[h+1] + (1 − b[h]) × o[h]) mod m`.
The signer supplies the following opening, in verification order.

1. The two-byte terminal index `LE(2, j[0])` and the state
   `advance(T[j[0]], X[j[0]], 0, 4 − q[0])`.
2. For each `h = 0 … 43`, the state
   `advance(A[h,k[h]], N[h,k[h]], 0, 4 − q[h+1])`.
3. The 14 Merkle siblings for leaf `s`.

To verify, read the terminal index as unsigned little-endian `j`
and require `j < m`. Advance the supplied terminal state from
`4 − q[0]` to 4 under `T[j]`. Hash the endpoint under
`02 || C || SN(j)` to get `node`. For increasing `h = 0 … 43`,
recover the parent and the sibling and update the node as follows.

```text
parent = (j − b[h] × o[h]) mod m
k      = (parent + (1 − b[h]) × o[h]) mod m
ours   = advance(A[h,j], node, 0, 4)
theirs = advance(A[h,k], supplied_sibling_state[h], 4 − q[h+1], 4)
(left, right) = (ours, theirs) if b[h] = 0, else (theirs, ours)
node   = H16(04 || C || BE(1, h) || SN(parent) || left || right)
j      = parent
```

Require `j = s`, then fold the 14 supplied Merkle siblings starting
from `node` at index `s` to recover the ring root.

### Upper Winternitz trees

Use two binary trees with heights `d[0] = 17` and `d[1] = 16`.
Starting with `position = p` and `child` equal to the recovered
ring root, process layers `l = 0, 1` in order. At each layer set

```text
leaf     = position mod 2^d[l]
position = floor(position / 2^d[l])
Cupper   = 0e || U || BE(1, l) || BE(8, position)
address  = 04 || Cupper || BE(3, leaf)
```

At each leaf, lane `i = 0 … 31` has chain prefix
`P[i] = address || BE(1, i)` and secret starting state
`Y[i] = PRF16(K, 09 || P[i])`. Its endpoint is
`advance(P[i], Y[i], 0, 15)`. The leaf value is
`H16(05 || address || endpoint[0] || … || endpoint[31])`.
Build upper Merkle trees with prefix `Cupper` and coordinate width 3.
The public root `Q` is obtained by building layer 1 with tree
position zero and enumerating all its leaves.

The signer MUST use the first unsigned counter `u`, starting at zero,
for which the 32 nibbles of
`H16(03 || address || child || BE(4, u))` sum to 320. Read the
high nibble first in each byte. Abort signing on exhaustion of the
four-byte counter. For the accepted digits `z[i]`, supply
`BE(4, u)`, the 32 states `advance(P[i], Y[i], 0, z[i])` in lane
order, and the `d[l]` Merkle siblings. Set `child` to that tree's
root before proceeding to the next layer.

The verifier recomputes the digits with the supplied counter, requires
their sum to equal 320, and finishes each chain from its digit to 15.
It hashes the ordered endpoints into the leaf, folds the path for
`leaf`, and uses the resulting root as `child`. After both layers,
require `child = Q`. Verification only tests the supplied counters.

### Script

Place the program at depth 0 through 128 in the P2MR tree. Prepend the six bytes `02 98 04 2b 05 01` to the instruction body below. Memory region 0 reserves 43 variable slots of at most 16 bytes. Memory region 1 holds a single fixed five-byte position. The two memory regions reserve 779 bytes in total.
Replace the four placeholders below with the corresponding raw 16-byte
values. Their zero-based offsets in the complete program are 24 for `<ring_seed>`
(`S`), 166 for `<ring_domain>` (`B`), 452 for `<upper_seed>`
(`U`) and 557 for `<upper_root>` (`Q`). Decode the other lines
as hexadecimal in order. The provisional Register Script version is
`da` and its TapLeaf hash is
`TaggedHash("TapLeaf", da || fd3d02 || program)`, where `fd3d02`
is the CompactSize encoding of 573. [Register entry and exit](register-script.md#entry-and-exit)

```text
21204c52382f6368616c6c656e67652f7631
<ring_seed>
02100304d400109f0102030432000020b22d02012508cc28ba0c00000000b207
02055202310020213600410837004906440706080833004f3050040bbc153050
04054f0c30080250111036707b05b62906b6040630b640c6b6606c0191500814
38cc0004ab080007bb051c0bbb290b4f080b08056d0188620198b1612010
<ring_domain>
600200010502b52d05012108fd3f000000000000b70705015207b82e05002258
1425284a1097212e025f04be097c12f825f00be317c62f8c1f1b3e363c6f38e1
31c5238d071d0e3a1c7438e831d323a907550eaa1d543aa835532aa915552aaa
15572aae155f2abe157f2afe15ff2bfe17ff2ffe1fff00010b103e8d0001eb0b
0e040f031100081b8f1200080b502b6b37730001eb0b10040f04130030080c10
3ecd010136f20002b6290653072626b7070506b505050653070400b5040501b8
2e0500ec0c0e040f04130030081bcf140030080c0bb9040506b7070901530700
04b9050901b92e0900ec0c0e040f04130030091bcf140030080b0cb52905c504
600215007b00040e2f0bb1712010
<upper_seed>
50015432011711b1000100170563051e0030230164031403020504168f13040b
05960cfb00a7060001c7824001501f0e38c600010910ef09080f0f0204301b6f
15049fb7063011530706067b0302104f0b7b0302114f0bcb90
<upper_root>
```

### Witness and work

The signature is exactly the following byte stream. Within each
repeated field, elements appear in the order specified above.

| Starting byte | Field | Bytes |
| ---: | --- | ---: |
| 0 | Randomizer and four-byte ring counter | 20 |
| 20 | Little-endian terminal index | 2 |
| 22 | Terminal state and 44 ring sibling states | 720 |
| 742 | 14 siblings for the top ring index | 224 |
| 966 | First upper counter, 32 chain states, 17 siblings | 788 |
| 1,754 | Second upper counter, 32 chain states, 16 siblings | 772 |
| | **Total** | **2,526** |

The first witness item contains the complete 2,526-byte signature.
The depth-one witness without an annex occupies 3,140 bytes, comprising
one count byte, 2,529 serialized stream bytes, 576 serialized program
bytes and 34 serialized control-block bytes. The signer must fix any
optional annex before signing because the transaction digest covers it.

The nine depth blocks require 72 steps to finish the disclosed ring
states. The known child takes another four steps at each of the 44 ring
heights. Each upper opening requires `32 × 15 − 320 = 160` steps.
Across both upper openings and the ring, verification executes 568 chain
rounds. Counting these rounds, entry and all fixed charges gives
3,232 ticks before index adjustments and chain revisits. Each of the
44 heights can add one dispatch for modular wraparound. A zero parent
index saves one SHA256 block. With at most four prefix segments, a
chain of `r` rounds adds at most `floor(r/2)` revisit ticks. The total
is at most **3,560 ticks** (`3232 + 44 + 284`).
The raw witness funds 3,304 CU. The 548-byte compact Zstd item
reduces the witness to 3,115 bytes and funds 3,279 CU or 13,116 ticks.
[Register work accounting](register-script.md#work-accounting)

## Rationale

The height-17 and height-16 split authenticates all 33 position bits
with two Winternitz openings. A fixed digit sum sets the upper chain
work before signing. The verifier reconstructs the 25 pairs of
base-five digits in counted loops and carries the 44 public offsets
in its program. These choices reduce the serialized verifier while
allowing every valid route to be spent without padding.

Building the public root entails `2^16 × 32 × 15 = 31,457,280`
upper chain rounds. Rebuilding both upper trees from the secret during
signing costs 94,371,840 such rounds, in addition to the ring, PRFs,
endpoint and Merkle hashes and counter searches. Under independent
uniform challenge digests a ring counter trial succeeds with probability
`(213526732 / 2^32) × (16381 / 16384) × (320 / 1024)^9`, since
each block has 320 admissible five-digit tuples. This gives about
707,843 trials per ring opening. The analogous mean for each upper
counter is about 7,667. It equals `16^32` divided by the coefficient
of degree 320 in `(1 + x + … + x^15)^32`.
[Alternative upper-tree profiles](studies/layered-ring.md)

## Security Considerations

The ring challenge selects a bottom key with replacement. Repeated
positions disclose more chain states and can make a fresh opening
computable from earlier openings. The retry test and constrained
depth distribution enter the published analysis. Its full-size
coverage estimate is approximate and addresses a forward-hashing
attack model. A concrete full-scheme forgery bound and a safe maximum
number of signatures per key remain open for this profile.
[Layered-ring coverage and limitations](https://github.com/bramcohen/layered-ring-hash-signatures/blob/a7f50dd6cb7350d2795037260483747396971be1/paper/ring-fts.tex)

Each upper Winternitz address authenticates one fixed child root. An
upper counter that varies across repeated visits can disclose different
states even for the same child root. Signers therefore fix the seeds,
the key, the profile and the counter-selection rule for the lifetime
of the key. The fixed sum makes distinct admissible codewords
incomparable coordinate by coordinate. Extending a disclosed chain
can only increase its index. This argument also relies on binding the
full child root, address and counter in the challenge, binding the
ordered endpoints to the public root, and the properties of the PRF
and truncated hash across all keys and addresses.

## Backward Compatibility

Spending through this template requires activation of P2MR and Register
Script. The leaf version and resource tariff used by this draft are
provisional. This application introduces a signature format and an
ordinary program for that leaf version. [BIP 360](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki) ·
[Register Script](register-script.md)

## Verification

The application tests check the ring offsets, compiled template,
signed witness and work receipt, and exercise rejection of altered
openings. The Lean replay covers the earlier fixed-word example. The packed
program and its counters still require a separate proof.
[Interpreter theorem](register-script.md#verification) ·
[Lean spend replay](lean/check_spends.py) · [RING tests](demo/test_layered_ring.py)

## Test Vector and Reference Implementation

The signed depth-one vector uses ring seed
`a237a359d0dbfadd99b7f3cd6e8def67`, upper seed
`6a4baf3152878f872733bf862a1c7a47` and upper root
`87f06aef1511878a6984540e46a7f414`. Its TapLeaf hash is `50b7b6643e4231041b2ed3b4f192866a6f1375ad90f62322848a4f6a35e1aed6`.
The transaction digest is `e4c897a15726b36d343db85dcd595da9aa9ebf38b685f142ee863f9b0bd5918b`.
The signed spend uses 3,453 ticks and its wtxid is
`c06e228332074a61442b25ab18e0cdfa03f2ff7ac19c9890c6df1e906c32546b`.

Run `python3 demo/deque_signatures.py ring` to replay the signed spend and `python3 demo/deque_signatures.py --generate ring` to regenerate it. The earlier flat verifier and its route counters are retained in the benchmark.
[Signed vector](demo/vectors/deque/ring.json) · [Flat-leaf benchmark](demo/vectors/layered_ring_spend.json) · [Compiler](demo/layered_ring_packed.py) · [Signer](demo/layered_ring_signer.py)
