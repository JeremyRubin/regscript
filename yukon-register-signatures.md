```
  BIP: ?
  Layer: Applications
  Title: Succinct Stateless Signatures for Register Script
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: 360
```

## Abstract

A compact stateless Winternitz code tree signature spends a depth-one
P2MR input with a **2,686-byte witness and no annex**. The complete
one-input transaction paying a 34-byte P2MR scriptPubKey occupies
**2,782 bytes**. Its 223-byte Register Script verifies a 2,424-byte
signature. Five small one-time signatures carry message bits in their
hash-chain positions. A two-layer hypertree authenticates the resulting
forest. A companion grouped profile uses 326,153 SHA-256 compressions
for key generation and over 71 million for cold signing. Other signed
profiles provide comparisons. The concrete forgery
bounds of these constructions remain open.
[Register Script](register-script.md) · [Signed vectors](#test-vectors) ·
[Grouped Winternitz code trees](fast-wct-signatures.md)

## Copyright

This document is licensed under BSD-3-Clause.

## Motivation

The accepted Yukon entry used for the comparison below has a
2,844-byte reusable signature and a 16-byte public key. Yukon's score
prioritizes signature length, with ties settled by the combined sizes of
the key generator, signer and verifier. A Bitcoin input must also pay for
its verifier program, witness framing and execution. The templates
compare those objectives under the same validation tariff.
[Competition](https://www.yukon.org/shrincspl-us) ·
[Accepted entry](https://www.yukon.org/api/submissions/ecd2db1d-8d63-4042-af66-69ecb5fa5c09) ·
[Scoring and security experiment](https://github.com/Layr-Labs/shrincs.golf/blob/c6b04585b21696b6c6e74b82d114a3bcd08c503d/RULES.md)

| Depth-one verifier | Decoded program B | Signature B | Raw witness B | Raw/ForHALF witness B | Executed ticks |
| --- | ---: | ---: | ---: | ---: | ---: |
| Standard SLH-DSA-SHA2-128s | 197 | 7,856 | 8,220 | 8,220 | 8,731 |
| Compact WCT, radix 128 | 223 | **2,424** | 2,686 | **2,686** | 3,017 |
| Compact WCT, radix 64 | 223 | 2,520 | 2,782 | 2,782 | 2,159 |
| Winternitz code trees (WCT5) | 232 | 3,068 | 3,355 | 3,353 | 2,709 |
| Fixed-sum hypertree with FORS | 174 | 4,320 | 4,549 | 4,549 | 3,595 |
| Fixed-sum hypertree with guarded graph | 339 | 3,120 | 3,516 | 3,486 | 5,637 |

The table reports the signed executions. Each fits the default
`164 + W` CU for its smaller physical witness, at four ticks per CU.
The standard verifier also funds its 13,239-tick upper bound.
[ForHALF program presentation](p2mr-program-compression.md) · [Executed examples](demo/deque_signatures.py)

The graph fixes the total number of edge and guard steps per
row. The WCT profiles fix the number of steps at each selected leaf.
Witness sizes include the 33-byte control block and all CompactSize
framing. Transaction base bytes are additional. The radix-128 raw
signature is 420 bytes shorter than the Yukon entry's. Compact WCT
carries 32 bytes of public-key material and has no corresponding
security certificate. [Standard signature template](slh-dsa-sha2-128s-script.md) ·
[Security considerations](#security-considerations)

## Specification

### Keys, encodings and transaction binding

Let `H(x)` be SHA-256 with standard padding, `h(x)` its first 16 bytes
and `F(K,x)` the first 16 bytes of HMAC-SHA256 with key `K`. The symbol
`||` denotes concatenation. All tag numbers in this specification are
decimal and occupy one byte. Define `BE(n,x)` as the unsigned big-endian
encoding of `x` in exactly `n` bytes. Hash bit offsets start at zero at
the most significant bit of the first byte. Nodes occupy 16 bytes.

For FORS, generate an independent uniform 32-byte secret `K` and
16-byte public seed `s`. For the graph, generate a uniform 32-byte
master secret. Let `P` be the ASCII bytes of `Bitcoin/P2MR/Yukon-graph/v1`.
Derive `K = HMAC-SHA256(master, P || "/secret")` and
`s = F(master, P || "/public")`, with the suffixes encoded in ASCII.
A wallet MUST use independent keys for each profile. Reusing a
Winternitz key to sign two different bottom roots can reveal additional
chain states.

For FORS, the guarded graph and WCT5, the public commitment is
`H(7 || s || top_root)`, where `top_root`
is the root of the highest layer at tree address zero. Derive it before
funding. The selected leaf is the profile's program with the 32-byte
commitment embedded as its final literal. The compact WCT program instead
embeds the seed and 16-byte root as specified below. Use the Register
Script witness format at any permitted path depth. The sizes in the
comparison table use a depth-one control block. [Register leaf](register-script.md#entry-and-exit)

Let `M` be the 32-byte output of `SIGHASH 0` at site `0xffffffff`
for the executing program and current transaction, including any annex.
For the FORS and graph profiles the signer sets `salt = F(K, 10 || s || M)`. The verifier reads the
16-byte salt from the signature and sets `D = H(0 || s || salt || M)`.
For those two profiles the 40-bit position is the unsigned integer in `D[17:22]`,
with half-open byte slices. Write this position as eight bytes in hash
inputs. The verifier obtains the bottom root from the selected profile
and uses it as the child for hypertree layer zero.

For an addressed chain, define `advance(p, x, a, b)` by starting at
`x` and applying `x = h(p || BE(1,j) || x)` for `a ≤ j < b`.
An empty step interval returns its starting node. At each Merkle
level order children by index, with the even child first.

### Winternitz code tree profile (WCT5)

This profile binds the message to five small Winternitz signatures, each
authenticated by its own Merkle path. Its three-layer hypertree signs
the resulting forest root. It uses the same encoding, hash functions,
witness format and `SIGHASH 0`. The following rules replace the FORS and
guarded-graph choices of keys, salt, addresses and openings.

**Keys and challenge.** Derive the 32-byte secret `K` and 16-byte
public seed `s` from a uniform 32-byte master as in the graph profile,
using the ASCII prefix `Bitcoin/P2MR/Yukon-WCT5/v1`. Commit to
`H(7 || s || top_root)`, where `top_root` belongs to layer 2, tree
zero. The signer takes the first 12 bytes of `F(K, 10 || s || M)`
and appends a four-byte big-endian counter to make the salt. Starting
at zero, select the first counter for which all five codewords below
are valid. Return failure on exhaustion. The verifier obtains the salt
from the signature and computes `D = H(0 || s || salt || M)`.

Let `bits(D,i,n)` be the unsigned value of the `n` bits beginning at
bit offset `i`. The 42-bit forest position is `bits(D,152,42)`. Set
`P = s || BE(8,position)`. For tree `j = 0..4`, its 9-bit leaf
index is `i = bits(D,100+9*j,9)`. Its four explicit chain starts are
`d[k] = bits(D,20*j+5*k,5)` for `k = 0..3`. Derive the fifth as

```text
d[4] = 118 - (d[0] + d[1] + d[2] + d[3])
```

Require `0 ≤ d[4] ≤ 31` independently in each tree. Every accepted
codeword leaves exactly `5 × 31 − 118 = 37` chain steps for that tree.
For example, four starts summing to 87 give a fifth start of 31.
A sum of 118 gives a fifth start of zero. Sums of 86 and 119 fail.

**Forest opening.** For tree `j` set `B = P || BE(1,j)` and
`A = 11 || B || BE(2,i)`. For each lane `k`, the secret is
`F(K, 8 || A || BE(1,k))` and the chain prefix is `A || BE(1,k)`.
Sign by advancing from zero to `d[k]`. Verify by advancing the five
supplied states from their respective starts to 31. Hash
`h(1 || A || endpoint[0] || … || endpoint[4])` to obtain the leaf.
Follow nine signed siblings, hashing each parent as
`h(2 || B || BE(2,height) || BE(2,parent_index) || left || right)`,
starting at height one. Serialize the five chain states followed by
the nine siblings for each tree in order. The initial hypertree child
is `h(12 || P || root[0] || … || root[4])`.

**Hypertree opening.** For each layer `l = 0..2`, take the low 14 bits
of the current position as `i` and the remaining high bits as `t`.
Set `B = s || BE(1,l) || BE(8,t)`, `A = 4 || B || BE(2,i)`
and use `t` as the next position.

1. Split the first 130 bits of `H(3 || A || child || BE(4,counter))`
   into 26 five-bit starts. Require their sum to equal 620. The signer
   MUST use the first passing four-byte counter, starting at zero,
   for that address and child. Exhausting the counter space fails.
2. Lane `k` begins at `F(K, 9 || A || BE(1,k))` and uses chain prefix
   `A || BE(1,k)`. The signer supplies the state at its start. Advance
   each to 31 and hash `h(5 || A || endpoint[0] || … || endpoint[25])`.
3. Fold fourteen siblings with parent hash
   `h(6 || B || BE(2,height) || BE(2,parent_index) || left || right)`.
   Set the child to that root. After the final layer check the public
   commitment. A child signed at any upper address is a fixed subtree
   root independent of the path opened through it.

Each layer serializes the counter, 26 states and fourteen siblings.
The 3,068-byte signature consists of the 16-byte salt, 1,120-byte forest
opening and three 644-byte layers. The stream begins with the 16-byte
public seed followed by the signature.

### Compact Winternitz code tree profile

The compact profile signs the same 42-bit address space with two
height-21 layers. Each upper signature authenticates a child with 22
radix-64 chains. A complete 42-sibling hypertree path therefore costs
672 bytes in either WCT profile. Removing an upper signature and using
22 states in each surviving signature saves 548 bytes, including one
four-byte counter.

**Key and forest.** Derive `K` and `s` as for WCT5 with the ASCII
prefix `Bitcoin/P2MR/WCT-compact/v1`. Generate the top root at
layer 1, tree zero. Embed the 16-byte public seed and 16-byte top root
in the program before funding. Compute `M` for this program and follow
the WCT5 salt search, 42-bit position, five 9-bit leaf indices and
fixed-sum codeword rules. Define `P = s || BE(8,position)`.

For forest tree `j`, set `B = H(13 || P || BE(1,j))[:17]` and
`A = 11 || B || BE(2,i)`. Open the five Winternitz states, using
the WCT5 secret derivation, chain prefixes and leaf hash with this
`A`. Fold the nine signed siblings in leaf-to-root order, hashing each
parent as `h(B || BE(2,height) || BE(2,parent_index) || left || right)`
with heights starting at one. The child entering the hypertree is
`h(12 || P || root[0] || … || root[4])`.

**Hypertree.** For each layer `l = 0, 1` in ascending order, let `i`
be the low 21 bits of the current position and `t` the remaining
high bits. Set `B = H(14 || s || BE(1,l) || BE(8,t))[:17]` and
`A = 4 || B || BE(3,i)`. Use `t` as the next position.

1. Read a four-byte counter. Split the first 132 bits of
   `H(3 || A || child || counter)` into 22 six-bit starts,
   most significant first. Require their sum to equal 1,096.
   Starting at zero, the signer MUST use the first passing counter
   for this child and address, encoded as `BE(4,c)`. Exhaustion fails.
2. Read 22 states in lane order. The secret at lane `k` is
   `F(K, 9 || A || BE(1,k))`. Sign by advancing from zero to the
   lane's start. Verify by advancing from that start to 63, using
   `A || BE(1,k)` as chain prefix. Set the leaf to
   `h(5 || A || endpoint[0] || … || endpoint[21])`.
3. Read 21 siblings in leaf-to-root order. Hash each parent as
   `h(B || BE(3,height) || BE(3,parent_index) || left || right)`
   with heights starting at one. Set the next child to the root.
   After layer 1, require that child to equal the program's embedded
   16-byte top root.

The signature is the 16-byte salt, 1,120-byte forest opening and two
692-byte upper openings. The witness stream contains exactly these 2,520
bytes. The program carries both public-key fields. As in WCT5, a
given upper leaf signs the root of a fixed subtree. Using the first
passing counter ensures that repeat visits open the same chain states.

#### Radix-128 compact profile

Use the compact construction above with derivation prefix
`Bitcoin/P2MR/WCT-compact/radix128/v2`. For each upper layer, use the
first 133 bits of `H(3 || A || child || BE(4,c))` as 19 seven-bit
digits. Require their sum to be 1,755. Use the first passing unsigned
32-bit counter starting from zero. Fail signing if the range is
exhausted. Derive lanes 0 through 18, advance each to step 127 in
key generation, and hash the 19 endpoints in lane order. Signing opens
the states at the selected digits, and verification advances them to
127. Each upper opening contains its four-byte counter, 19 states and
21 siblings, for 644 bytes. The two openings, salt and forest opening
total 2,424 bytes.

### Four-layer hypertree for FORS and the guarded graph

Each layer has height 10. For layer `l` in increasing order, split
the current position into the low 10-bit leaf index `i` and the
remaining high bits `t`. Use `t` as the position at the next layer.
Set `B = s || BE(1,l) || BE(8,t)` and `A = B || BE(2,i)`.
A layer opening consists of a four-byte counter, 22 Winternitz states
and ten leaf-to-root Merkle siblings. It occupies 516 bytes.

1. Compute `H(3 || A || child || counter)`. Split its first 132 bits into
   22 six-bit digits, most significant first. **Require their sum to
   equal 1,064.** A signer tries counters from zero in ascending order,
   serialized as `BE(4,c)`. Exhausting the range fails signing. For a
   fixed address and child it MUST use the same first passing counter.
2. For lane `j` let `p = 4 || A || BE(1,j)` and let its secret be
   `F(K, 9 || A || BE(1,j))`. The signer opens the state at step
   `digit[j]`. The verifier advances it from that step to 63.
   Hash `5 || A` followed by the 22 endpoints in lane order with
   `h` to obtain the XMSS leaf.
3. Starting at that leaf, fold the ten supplied siblings. At height
   `k = 1..10` shift the current index right by one to get parent
   index `p`, and hash
   `h(6 || B || BE(2,k) || BE(2,p) || left || right)`.
   The result at height ten becomes the next layer's child.

After layer 3, require `H(7 || s || child)` to equal the committed
32 bytes. A signer derives all 1,024 leaf keys in the relevant tree,
or uses cached nodes computed from the same key and address. The child
signed at an address is a fixed subtree root. Repeated visits to that
address must therefore reproduce the same Winternitz transcript.

### FORS bottom

Split the first 130 bits of `D` into ten 13-bit indices. Tree `j`
contains 8,192 leaves. The absolute leaf index `i` is `8192*j`
plus the selected index. Let `B = s || BE(8,position)`. At each
tree the signer supplies a secret `z = F(K, 8 || B || BE(3,i))`
and thirteen siblings. The leaf is
`h(1 || B || BE(3,0) || BE(3,i) || z)`.
At heights `k = 1..13` the parent at absolute index `p` is
`h(1 || B || BE(3,k) || BE(3,p) || left || right)`.
After all ten paths, compute the child root as
`h(2 || B || root[0] || … || root[9])`.
The bottom opening occupies `10 × 14 × 16 = 2,240` bytes.

### Guarded graph bottom

The graph has twelve rows. Row zero contains 32 owner trees. Each
other row contains 256. Each owner tree has 16 leaves. The choice of
opening changes the path to the graph root. All node values in the
graph are determined by the key and position before that choice.

Take the first owner from the five high bits of `D[28]`. The 12 nibbles
of `D[22:28]`, high nibble first, give one leaf `i` per row. Starting
at row zero, the owner of the next row is `16*(owner mod 16) + i`.
In row `r`, split byte `D[r]` into four two-bit digits `d[0..3]`,
most significant first, in order from the leaves upward. The guard
digit is `g = 12 − sum(d)`. Thus the five digits always sum to 12.

For owner `o` in row `r`, set
`A = s || BE(8,position) || BE(1,r) || BE(1,o)`. The following
rules define both the committed graph and its openings.

* At leaf `i`, append `BE(1,i)` to `A` to obtain `L`.
  The guard seed is `F(K, 16 || L)`. Advance it from 0 to 12 with
  prefix `11 || L`. The leaf is `h(12 || L || guard_end || child)`.
  In row 11 the child is 16 zero bytes. Otherwise it is the root of
  owner `16*(o mod 16) + i` in row `r+1`.
* At height `k = 0..3` above the leaves, advance each node with index
  `j` through three steps with prefix `13 || A || BE(1,k) || BE(1,j)`.
  Combine the two endpoints for parent `p` as
  `h(14 || A || BE(1,k) || BE(1,p) || left_end || right_end)`.
* Serialize row openings from row 11 down to row zero. Each contains
  the guard state advanced to `g` and four sibling states advanced to
  `d[k]`, in increasing `k`. The verifier completes the guard, hashes
  the leaf with the preceding child root, then ascends its four edges.
  At each edge it advances its own node from 0 to 3 and the signed
  sibling from `d[k]` to 3, using each node's own index. This takes
  exactly 24 chain steps per row including the guard.
* Fold the 32 row-zero roots into a height-five binary tree. At height
  `k = 1..5`, use
  `h(15 || s || BE(8,position) || BE(1,k) || BE(1,p) || left || right)`.
  Append the five siblings for the initial owner in leaf-to-root order.
  The resulting root is the first hypertree child.

There are `12 × 5 + 5 = 65` signed nodes, totaling **1,040 bytes**.

### Witness and bytecode

Each signature serializes `salt || bottom_opening` followed by the
layer openings in ascending order. For WCT5, FORS and the guarded
graph the first witness item is `s || signature`. For compact WCT it
contains the signature alone. Normal register exit enforces complete
consumption of this item.
The remaining witness items are the program, control block and optional
annex. The signed graph witness occupies 3,516 bytes raw or 3,486 bytes
with the tagged ForHALF item. The latter contributes 3,650 CU and the
verification spends 5,637 ticks.

Each program uses provisional leaf version `0xda`. Prefix the instruction body below with the bank directory from this table. All offsets in the body listings count from the first instruction after that directory.

| Profile | Directory hex | Fixed slots in bank order |
| --- | --- | --- |
| Compact WCT, radix 128 | `01 10 13 00` | 19 × 16 bytes |
| Compact WCT, radix 64 | `01 10 16 00` | 22 × 16 bytes |
| WCT5 | `01 10 1a 00` | 26 × 16 bytes |
| FORS | `01 10 16 00` | 22 × 16 bytes |
| Guarded graph | `02 10 16 04 0c 00` | 22 × 16 bytes and 12 × 4 bytes |

**Compact WCT.** Concatenate the following fields, substituting the raw
16-byte public seed for `<s>` and the raw 16-byte root for
`<top_root>`. The seed starts at byte offset 3 and the root at offset
203 of the 219-byte instruction body.

```text
b00010
<s>
0110d200132004100001023403982a086d02000450044a38436409023a430014
039a0a0405041611031d0d3069031b060850030f3cca0001010b10ef0b0c1f0f
020930ac0a1f08bc050c160b10ef0b0c1f0f0209141710031109847f0608092f
071710031c0d8450014b38042b15033404002b081611041e0030046903140608
0c041a11041309070c9a0a000616ac0a0002ccff02044850150f3cca0001010b
10ef0b0c3f0f020930171003150995770608154f07c7ff10
<top_root>
```

For radix 128, use the same 219-byte layout and substitute the following
bytes in addition to the profile's public seed and top root.

| Zero-based byte offset | 159 | 160 | 168 | 169 | 171 | 183 | 193 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Radix-128 byte (hex) | 07 | 13 | 06 | db | 12 | 7f | 92 |

The WCT5, FORS and guarded-graph program prefixes are shown below. Append
the 32-byte public commitment directly to the chosen prefix. The final
three prefix bytes introduce the literal for the equality check.

**WCT5**

```text
00100110d200132004100001023403982a086d02000450044c38436409023a43
0014039a0a04050466020d3069031b060850030f3cca0001010b10ef0b0c1f0f
020930ac0a1f08bc050c160b10ef0b0c1f0f020914171003110984650212067f
0508092f071710031c0d8450024d3804320e0234040032086603003004690314
06080c041a11041309070c9a0a00051aac0a0002ccff02026c50190f3cca0001
010b10ef0b0c1f0f020930171003150999650216067705080e2f071720031700
07c7ff20
```

**FORS**

```text
00100110d20013200410000102348311050865031100045009103643000d0246
30060d037f05068d4fff1710041200048950034d3804360a0234040036086503
003004690205080c041a11041309070c9a0a000616ac0a0002ccff0204285015
103cca0001010b10ef0b0c3f0f03140930171003150995650216057705080a2f
07172003170007c7ff20
```

**Guarded graph**

```text
00100110d2001320041000010234831105083d03e00501500b1d3843b0040139
c30001016504300d0809b019053d0d0404014d0d080401b70010000000000000
00000000000000000000500b77b51a3685000202660300040638850201019905
180204aa0903010b10eb0b0a0c0f031b06081710051c06080b075003473ac900
01013c08070101bc0a0c3d080007014e0d0c0101e70710030f041d0630080b10
eb0b0a030f041d06300eb0140c09091710061e06300d070b1710061e06300d0b
07b8150d3803e0050166031f0004770608050f0750034d3804360a0234040036
086503003004690205080c041a11041309070c9a0a000616ac0a0002ccff0204
285015103cca0001010b10ef0b0c3f0f03140930171003150995650216057705
080a2f07172003170007c7ff20
```

## Rationale

### What carries over from Yukon

The graph preserves the idea of linking small owner trees through a
shifted leaf index and opening partially advanced siblings. The fixed
digit sum trades signing time for predictable verification work.
Register Script can implement both with `DIGITS`, `SUM_ABS`, `CHAIN`,
`PATH` and `REPEAT`. The graph saves 1,200 signature bytes over FORS in the bottom opening.
After paying for its larger program, the graph saves
**1,033 funded witness bytes** at depth one. WCT5 reduces the funded
witness by 1,194 bytes relative to FORS.

For the four-layer FORS and graph profiles a power-of-two radix permits
direct digit extraction. Every accepted layer performs `22 × 63 − 1064 = 322`
chain steps. For uniform hash outputs the probability that one counter
works is the coefficient of `x^1064` in `(1 + x + … + x^63)^22`
divided by `2^132`. That is one success per **3,922,134 trials** on
average, per layer, before accounting for tree construction. The historical flat-leaf FORS
vector took 17,945,144 counter trials across four layers. Caching the
upper tree and its signatures can reduce repeat signing work. A signer
that exhausts the specified counter space returns failure.

### Why the earlier WCT5 design fits

Yukon’s WCT5-H42 entry used five height-nine trees. Each selected leaf
authenticated five radix-32 chains with 35 remaining steps in total.
It decoded a rank into one of 82,076 permitted codewords. The register
profile obtains four digits directly from the digest and computes the
fifth by subtraction. Raising the remaining-step sum to 37 gives
100,640 permitted codewords. The signer searches for a digest that
passes all five local checks. The verifier needs no rank table, variable
length proof or graph traversal beyond the ordinary Merkle paths.
[Historical Winternitz forest](https://github.com/Layr-Labs/shrincs.golf/blob/407df772d59e7586c6afce77e397b6d68ee1a542/submission/ShrincsGolfCandidate/Wct5/Scheme.lean) ·
[Historical codebook](https://github.com/Layr-Labs/shrincs.golf/blob/407df772d59e7586c6afce77e397b6d68ee1a542/submission/ShrincsGolfCandidate/Wct5/Codebook.lean)

The trade is signer work. Under a uniform digest, the chance that all
five tree challenges pass is `(100640 / 2^20)^5`, or one in about
122,785. For each upper layer, the chance of a passing counter is the
coefficient of `x^620` in `(1 + x + … + x^31)^26` divided by `2^130`,
or one in about 10.4 million. Forming an uncached upper tree also
requires generating 16,384 Winternitz public leaves. On the verifier
side, there are exactly 185 forest chain steps and 558 upper chain
steps. The 3,353-byte depth-one witness using ForHALF contributes 3,517 CU.
The signed WCT5 execution spends 2,709 of the corresponding 14,068
ticks. The chain round count is fixed. The prefix revisit charge
depends on their distribution.

### Why use two height-21 layers?

Hashing the one-byte tree type, full seed and address gives each tree
a 17-byte context. Merkle parent preimages then occupy 53 bytes in
the forest and 55 bytes in the hypertree. Both fit in one padded
SHA-256 block. The same context personalizes the Winternitz leaf
addresses in that tree.

Changing the upper geometry reduces the signature from 3,068 bytes
to 2,520 while retaining the WCT5 bottom challenge. The price is
building large Winternitz trees. WCT5 generates 16,384 public leaves
and runs 13,205,504 chain steps for one upper tree. Compact WCT generates
2,097,152 public leaves and runs **2,906,652,672 chain steps per tree**,
before secret derivation and Merkle hashing. The funding key requires
the top tree. Each distinct layer-zero tree used by a signer incurs
the same construction cost unless its nodes were precomputed. A cache
of all 16-byte nodes of one tree occupies approximately 64 MiB.

Under a uniform digest model, the probability of a passing compact
upper counter is the coefficient of `x^1096` in
`(1 + x + … + x^63)^22` divided by `2^132`. The expected search is
29.1 million trials per upper opening. The forest salt search is the
same as in WCT5. Verification completes 185 forest steps and
`2 × (22 × 63 − 1096) = 580` upper steps on every accepted opening.
At depth one the 2,782-byte witness contributes 2,946 CU. Verification
spends 2,159 ticks, leaving 9,625. The signed vector executes 286 instructions
and 870 hash calls totaling 887 SHA-256 compression blocks, excluding
the separately charged transaction digest.

### How the scalar chain price changes the choice

Six fewer 16-byte upper states save 96 bytes across the two radix-128
openings. Verification uses
185 forest rounds and `2 × (19 × 127 − 1,755) = 1,316` upper rounds.
Their preimages each fit one padded SHA-256 block. The signed execution spends 3,017 ticks, leaving 8,383 of the 11,400
ticks funded by the witness. Lowering the target sum by one adds two
upper rounds. The exact tick change also depends on the per-chain
prefix revisits.

Each height-21 upper tree now takes **5,060,427,776 chain steps**
before PRFs, endpoint hashes and Merkle parents. Cold key generation
builds one such tree. Cold signing builds two, including the top tree
when its public nodes are unavailable. Both exceed the Yukon budgets.
The mean upper counter search falls from 29.1 million to 163,476 trials
per opening. Under independent uniform hash outputs, the acceptance
probability `p` is the coefficient of degree 1,755 in
`(1+x+…+x^127)^19` divided by `2^133`. The probability of exhausting
an upper counter at any of the key's addresses is at most
`(2^42 + 2^21)(1−p)^(2^32) < 2^-37861`. The four-byte counters
permit this availability bound. Three-byte counters at the same sum
would save two signature bytes and still fit the smaller witness budget.
Replacing the exponent `2^32` by `2^24` bounds the probability of
any upper-counter exhaustion by `2^-106` under the same hash model.

Each earlier profile can keep its geometry and four-byte upper counters
while using the most probable upper digit sum. The following historical projections use the flat encoding and its original tariff. They
change only the sum. For positive integer radix `b`, lane count
`n` and sum `s`, the mean counter search is
`b^n / [x^s](1+x+…+x^(b−1))^n`. Lowering the sum by one adds one
verification unit per upper layer.

| Earlier profile | Upper sum, published → projected | Mean upper trials, published → projected | Projected work / budget | Witness B |
| --- | ---: | ---: | ---: | ---: |
| Compact WCT, radix 64 | 1,096 → 693 | 29,054,291 → 219 | 2,739 / 3,349 | 2,778 |
| WCT5 | 620 → 403 | 10,404,726 → 119 | 3,130 / 3,922 | 3,351 |
| FORS | 1,064 → 693 | 3,922,134 → 219 | 4,557 / 5,116 | 4,545 |

These are parameter comparisons. The published signatures commit to
the original programs. Implementing any of the projected sums requires
dedicated keys and newly signed inputs. The guarded graph's 3,510-byte
natural witness funds 4,081 units. Of the published profile's
5,002-unit charge, 3,714 are independent of the upper sum. A budget of
367 units for upper rounds permits 364 rounds across four equal layers.
This requires a sum of at least 1,295 per layer, costing about 1.9 × 10¹⁷ expected counter
trials per layer. With the four-byte counters, even one such opening
is exceedingly unlikely to be available.

### What an exact port costs

The table compares two accepted Yukon submissions under the competition's
own accounting. Program image sizes include embedded data. These bytes
would be local implementation storage in a native implementation. They
are neither measured Register Script lengths nor on-chain witness bytes.

| Submission | Raw signature | RV64 verifier image | All three program images |
| --- | ---: | ---: | ---: |
| [2,844-byte ranked-codeword entry](https://github.com/Layr-Labs/shrincs.golf/blob/c6b04585b21696b6c6e74b82d114a3bcd08c503d/submission/ShrincsGolfCandidate/F5_2871/Machine/Images.lean) | 2,844 B | 240,648 B | 483,956 B |
| [Earlier radix-based entry](https://github.com/Layr-Labs/shrincs.golf/blob/555e8832c1c06768e6df69e93700b71871912c5d/submission/ShrincsGolfCandidate/F5_2871/Machine/Images.lean) | 2,849 B | 6,044 B | 14,748 B |

Five additional signature bytes buy a much simpler WOTS digit decoder
in the second entry. It divides words by a layer-specific radix and
derives the last digit from the sum. The 2,844-byte entry recovers a bounded
fixed-sum tuple from its rank using roughly 230 kB of precomputed
decoder tables in the ranked machine image. That table size is a choice
of implementation. Its inclusion in a spending Script is optional.
[Predecessor digit extraction](https://github.com/Layr-Labs/shrincs.golf/blob/555e8832c1c06768e6df69e93700b71871912c5d/submission/ShrincsGolfCandidate/F5_2871/DigitsCarry.lean) ·
[Dense ranking](https://github.com/Layr-Labs/shrincs.golf/blob/c6b04585b21696b6c6e74b82d114a3bcd08c503d/submission/ShrincsGolfCandidate/F5d/DenseRank.lean)

For a concrete comparison, the source replay instantiates Yukon's ideal
hash with ordinary SHA-256 of its exact request bytes. The independently
written verifier matches the complete hash-request transcript of the
promoted RV64 image on a signed Bitcoin transaction digest. It makes
2,308 short (64-byte) requests and four long (384-byte) requests.
That is 2,332 modeled request blocks and **4,644 actual SHA-256
compression blocks** with padding. The upstream universal bound of
568,800 modeled cycles includes early rejection. It supplies neither a
native CPU time nor a Register Script work price.
[Source verifier and signed comparison](demo/test_yukon_reference.py) ·
[Certificate entry point](https://github.com/Layr-Labs/shrincs.golf/blob/c6b04585b21696b6c6e74b82d114a3bcd08c503d/submission/Solution.lean)

The same entry's key generator and cold signer cost **355,071** and
**3,537,252** Yukon blocks on this Bitcoin digest. Its accepted
certificate covers both work distributions. The Bitcoin fixture uses
a Schnorr leaf to produce a transaction digest. Translating the
SHRINCSPL-US verifier to a Register Script leaf is a separate requirement.
[Reproduce all three stages](demo/README.md#replaying-the-certified-yukon-entry) ·
[Accepted submission](https://www.yukon.org/api/submissions/ecd2db1d-8d63-4042-af66-69ecb5fa5c09)

A 3,891-byte self-transfer with 96 bytes outside the witness contributes
`164 + (3,891 − 96) = 3,959` CU, or 15,836 ticks, by default. With
SHA-256 over the exact request bytes, issuing a separate `HASH` for
each request costs at least 4,644 ticks for compression alone. The
release `CHAIN` price charges full-preimage blocks on each round and
a fee for revisiting prefix spans. The Yukon recurrence below requires a different
state projection between rounds. A lower bound for the separate-`HASH`
translation does not establish one for every possible implementation. [Register work accounting](register-script.md#work-accounting)

The following component measurements used the historical scalar interpreter and its tariff. They illustrate where the exact design spends wire bytes.

* **Hash-chain projection.** The original chain keeps the low 123 bits
  and a base-35 digit derived from the high 128 bits of *each* digest.
  The next 64-byte request places those fields at separate offsets.
  Running a full 17-step chain from the signed trace took 164 bytes of
  register code, 989 instruction dispatches and 1,693 work units,
  including setup and endpoint checking. Ordinary `CHAIN` on 17
  truncated-hash steps took 45 units for the same 34 SHA-256 blocks.
  It computes a different endpoint. This recurring cost motivated the
  16-byte truncation in the register templates. [Executable comparison](demo/yukon_register_kernel.py)
* **Wire packing.** The 2,844-byte entry packs 177 radix-35 digits and a 210-bit
  header into 140 bytes. Encoding each digit in six bits expands the
  tail to 159 bytes, bringing that signature representation to 2,863
  bytes. The conversion is reversible. A 107-byte register component
  decodes it, including rejecting digits above 34, in 621 work units.
  This removes the large integer division from the wire decoder.
  The remaining hash recurrence and WOTS rank checks still need a full
  Register Script implementation for the original construction.
  [Tail decoder and round-trip test](demo/test_yukon_register_tail.py)

## Security considerations

The accepted Yukon result establishes classical, single-key strong
unforgeability in its random-oracle experiment. For up to `2^40`
signing requests, the bound is `Q / 2^127`, where `Q` counts hash
calls by all parties including the signer. Its completeness and signing
work statements also quantify over the ideal oracle. Instantiating that
oracle with SHA-256 and replaying one signature tests the concrete implementation. A security reduction for
that instantiation and a quantum random-oracle analysis remain open. [Formal experiment](https://github.com/Layr-Labs/shrincs.golf/blob/c6b04585b21696b6c6e74b82d114a3bcd08c503d/RULES.md)

The register profiles change the hash domains, node distributions, tree
geometry and digest-to-digit mapping. The certificate applies to the
original competition entry. All four register profiles pass truncated
16-byte roots across layer boundaries.
The 2,844-byte entry retains a full 32-byte digest at several of those boundaries.
The graph also changes its guards, caps and tuple sets. Equal sums give
a specific one-time property. Two different tuples with the same sum each
have a smaller digit in at least one position compared with the other. This alone
does not bound forgery after many openings. For the four-layer FORS
and graph profiles, about `2^110.10` tuples meet the chosen sum out
of `2^132` possible upper digit strings.
A security analysis must account for grinding, multi-target queries
and the signer's counter convention.

The FORS and graph profiles have `2^40` bottom addresses. Assuming independent uniform
positions, after `2^20` distinct signed messages the probability of at
least one repeated position is about 39%. Repetition exposes additional
FORS secrets or graph openings at that address. It does not by itself
constitute a forgery. Verification accepts a supplied salt, so the
honest birthday estimate cannot serve as an adversarial key-lifetime
bound. The schemes have no established concrete signing lifetime,
multi-user bound, FIPS 205 equivalence or NIST security category.

These WCT profiles use a 42-bit address. At `2^21` honest signatures
the same birthday estimate is about 39%. A fixed-forest challenge has
`2^45 × 100640^5` accepted index/codeword combinations (about
`2^128.09`). The upper fixed-sum rule admits about `2^106.69` tuples for
WCT5, `2^107.21` for radix-64 compact WCT and `2^115.68` for radix
128. The new upper chains permit up to 127 advancement steps per lane,
which a concrete reduction would also have to account for. These cardinalities alone give
no forgery bound or per-key signing limit. Compact WCT publishes its
16-byte top root directly. The P2MR output commits to the root and
seed through the program's TapLeaf hash. A security argument must also
account for collisions across the 136-bit tree contexts and the
subsequent 128-bit node hashes.

When a forest address repeats,
a selected Winternitz leaf can open more than once. Its local fixed
sum prevents a second distinct tuple from being reached solely by
advancing every state of a single opening. Security under multiple
openings, chosen salts and multiple keys requires separate analysis.
Yukon’s occupancy argument uses the original parameters and sampling
rule. [Original occupancy model](https://github.com/Layr-Labs/shrincs.golf/blob/407df772d59e7586c6afce77e397b6d68ee1a542/submission/ShrincsGolfCandidate/Wct5/Security/WctOccupancy.lean)

### Coverage after many signatures

For a uniform `h`-bit position, the probability of any repeated position
among `q` independent draws is at most `q(q−1)/2^(h+1)`. Requiring that
probability to stay below `2^-32` gives 23, 45 and 128 draws for the
40-, 42- and 45-bit profiles respectively. That calculation counts two
openings even when they disclose exactly the same information.

A more relevant question is whether previous openings under one key
cover the bottom opening required by a new challenge. In the ideal
challenge model, at **2⁴⁰ distinct honest signing queries** the bound for
either compact WCT profile or WCT5 is below **2⁻¹²⁹ per fresh raw
challenge**. For example, the radix-128 profile achieves that result with
its existing 2,424-byte signature. The FORS, guarded-graph and grouped
WCT results use the same experiment. The analysis includes repeated
visits and gives the assumptions needed to interpret the bounds. A full
signing lifetime also depends on the rest of the construction and on the
adversary’s hash queries. [Calculations for all profiles](signature-lifetime-analysis.md)

## Backwards compatibility and deployment

These templates require the proposed Register Script semantics to be
active on P2MR. They introduce no opcode, leaf version, sighash flag or
new consensus tariff. A wallet must select the correct template and
commitment when creating the output. Each template uses its own opening
format and dedicated keys. A pre-activation node may accept an unrecognized
leaf without enforcing its conditions.

## Verification

The application tests replay the signed WCT, FORS and guarded-graph
leaves and check their byte templates, authentication paths, transaction
binding and work. The interpreter documentation states the scope of the
Lean model. The signers and the schemes' security arguments have their
own proof obligations. [Interpreter verification](register-script.md#verification) ·
[Compact WCT tests](demo/test_wct_compact.py)

## Test vectors

Run the signed examples with the reference interpreter:

```sh
python3 demo/deque_signatures.py wct wct-radix64 wct5 yukon-fors yukon-graph
```

The two compact WCT self-transfers occupy 2,782 bytes (radix 128) and 2,878 bytes (radix 64). WCT5 occupies 3,451 bytes. The two remaining examples pay to the fixture’s one-byte output script. The historical table below retains the original transaction digests and signer measurements for the flat programs.
[Radix 128](demo/vectors/deque/wct.json) · [Radix 64](demo/vectors/deque/wct-radix64.json) · [WCT5](demo/vectors/deque/wct5.json) · [FORS](demo/vectors/deque/yukon-fors.json) · [Guarded graph](demo/vectors/deque/yukon-graph.json)

### Historical flat-leaf vectors

The public test fixtures contain the complete program, signature,
control block, spent scriptPubKey and serialized witness hash. The
transaction fixture supplies one 100,000-satoshi spent output, a
90,000-satoshi output, sequence `0xfffffffd`, version 2 and locktime
zero. All register spends use the default sighash. The WCT transactions
pay back to the spent P2MR scriptPubKey. [Transaction inputs](demo/fips205_spend.py)

| Vector | TapSighash | SHA-256 of serialized input witness |
| --- | --- | --- |
| [Compact WCT, radix 128](demo/vectors/wct_compact_radix128_spend.json) | `0a3e56579484837b3b33e8f0678d6e4ab3a06be6c160ae9f2f3c380ab6808154` | `31a978dc92f9be93e186467b83639197403e9b4e39b40bc425474103cefe7ab5` |
| [Compact WCT, radix 64](demo/vectors/wct_compact_spend.json) | `fa066e286e086d81d16a4f593fe1f46690397e35fd34fa231215bb327874b45c` | `835ab20b6d90801040fef672b841e4cf594134a3bf9991b3e65415d1da74331b` |
| [WCT5](demo/vectors/yukon_wct_spend.json) | `bd88e2286e5506d9eae388c5538edca7bd1fbb762ca439b6e4dfcf0a39399992` | `c23f86769933db08b52e6a7028b426e61af80824eacfac218869fa2855311b3f` |
| [FORS](demo/vectors/yukon_portable_spend.json) | `1faf2618f56f0993c47d9b716135d2b753e1e8a92ab673b586a7bc04eda61b1a` | `ab9f80255d26f5524b4cf0999c120b4953b38288db45571882dfb291f3d0d384` |
| [Guarded graph](demo/vectors/yukon_register_spend.json) | `6c910d5f2099d49af09b2ad46034828139886f60e7025bd44c57b8e0c126fca6` | `de73273e3423741a472c3a89cafa68e29affe8d247490397201a136603aeb92f` |

For WCT5 the stream carries 3,084 bytes of seed and signature. Add its
three-byte length, the one-byte item count, the 229-byte framed program and
the 34-byte framed control block to obtain 3,351 witness bytes. The
transaction has 94 stripped bytes and two SegWit marker/flag bytes. Its
weight is 3,729 WU (933 vB), and its wtxid in display order is
`184f4692e7c7a32e43bab7a205e0104020e24144a08e3d4c98728353e41a71ac`. Additional
inputs, outputs or control-path levels change the transaction size.

For radix-64 compact WCT the witness contains 2,520 signature bytes,
the three-byte stream length, the one-byte item count, the
220-byte framed program and the 34-byte framed control block, totaling
2,778 bytes. The same 94 stripped transaction bytes and two SegWit
marker/flag bytes bring the full transaction to 2,874 bytes, a weight
of 3,156 WU (789 vB). Its wtxid in display order is
`8c903b234925b1a806ce005454baf5362351beb3910e683f7bc2773b51b3bf3f`.
Relative to WCT5, the difference is 548 signature bytes, 16 seed bytes
removed from the stream and nine program bytes.
Generation took 160,903 forest salt trials and 19,169,046 and 54,323,213
upper counter trials, counting the successful candidates.

The radix-128 vector uses 33,791 forest salt trials and 94,194 and
243,110 upper trials. Its 2,682-byte witness and 96 additional bytes
produce a 2,778-byte self-transfer weighing 3,060 WU (765 vB). Its
wtxid is `efcef1a96b8600a11809167b138719667545ba009e44ce265629a17054b3c748`.

Execute the published vectors offline. The WCT5, FORS and guarded-graph
programs accept `--generate` to regenerate their test keys and signatures.
Compact WCT accepts `--tree-builder PATH` for fresh key and signature
generation using the native builder. [Build and regeneration instructions](demo/README.md#regenerating-the-two-layer-wct-vector)

```sh
python3 demo/wct_compact.py
python3 demo/wct_compact.py --radix128
python3 demo/yukon_wct.py
python3 demo/yukon_portable.py
python3 demo/yukon_register.py
python3 -m unittest discover -s demo -p 'test_yukon*.py'
python3 -m unittest discover -s demo -p 'test_wct_compact.py'
```

## Acknowledgments

The comparison uses the SHRINCSPL-US challenge and the cumulative work
of its contributors. The 2,844-byte submission was promoted under
`ercumentyildirim` and credits earlier radix-35 and dense-label
submissions. The challenge repository and Lean submission have their
own Apache-2.0 license. The Bitcoin profiles, reference verification
code, SHA-256 test vectors and measurements here are independent work.
[Submission history and credits](https://www.yukon.org/api/submissions/ecd2db1d-8d63-4042-af66-69ecb5fa5c09) ·
[Upstream license](https://github.com/Layr-Labs/shrincs.golf/blob/c6b04585b21696b6c6e74b82d114a3bcd08c503d/LICENSE)
