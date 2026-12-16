```
  BIP: ?
  Layer: Applications
  Title: Grouped Winternitz Code Trees
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: 360
```

## Abstract

How much signing work can a wallet save by carrying a larger signature?
This draft places 64 forests in each group. Each forest consists of
small hash trees. Three Winternitz signatures link the group to the
public key, and a six-level Merkle path identifies a forest within the
group. To make a key, the wallet builds only the top tree.

In the three-layer example, key generation takes **326,153 SHA-256
compressions** for a 16-byte public key. Signing from the secret without
cached trees takes about 71 million compressions. The signature,
including the public seed, is **3,468 bytes**. The signed one-input,
one-output transaction is **3,852 bytes**. The five-layer version uses
a 3,962-byte signature and takes 235,017 compressions to make the key
and 3,038,524 to sign the example. Both profiles have open security
bounds. [Register Script](register-script.md) ·
[Signed transaction](demo/vectors/deque/wct-fast.json)

## Motivation

The succinct Winternitz code tree (WCT) profile uses two height-21 trees
to connect a forest to the public key. Making its top tree takes over
2.9 billion chain steps. This profile uses three trees of heights 15, 15,
and 9. To make the public key, the wallet builds the 512 leaves of the
height-nine tree.

The Yukon SHRINCS+ benchmark starts both key generation and signing from
the 32-byte secret. Signing starts with the message and secret, so the
reported work includes building the trees the signer needs. The table’s
succinct WCT row uses the earlier flat-leaf
example. [Succinct WCT](yukon-register-signatures.md#compact-winternitz-code-tree-profile) ·
[Yukon programs and budgets](https://github.com/Layr-Labs/shrincs.golf/blob/c6b04585b21696b6c6e74b82d114a3bcd08c503d/RULES.md#honest-experiment)

| Profile | Public key | Signature | Depth-one witness | Full P2MR self-transfer |
| --- | ---: | ---: | ---: | ---: |
| Succinct WCT, radix 128 | 32 B | 2,424 B | 2,682 B | 2,778 B |
| This profile | 16 B | 3,468 B | 3,756 B | 3,852 B |
| Five-layer radix-32 profile | 16 B | 3,962 B | 4,250 B | 4,346 B |
| Earlier five-layer fast prototype, as published | 16 B | 4,532 B | 4,795 B | 4,891 B |

## Specification

### Hashes, keys and messages

`H(x)` is SHA-256 with standard padding. `h(x)` is its first 16
bytes and `F(K,x)` is the first 16 bytes of HMAC-SHA256 with key
`K`. The notation `||` concatenates byte strings. A numeric hash
tag is one byte, written in decimal. `BE(n,x)` is the unsigned
big-endian encoding of `x` in exactly `n` bytes. `bits(x,o,w)`
returns the unsigned `w` bits beginning at offset `o` from the
most significant bit of the first byte. All Merkle nodes and chain
states occupy 16 bytes.

Generate a uniform 32-byte master secret. Let `P` be the ASCII
string `Bitcoin/P2MR/WCT-fast/v2`. Derive the secret chain key
`K = HMAC-SHA256(master, P || "/secret")` and the public seed
`s = F(master, P || "/public")` using ASCII suffixes. Build the
top tree for layer two and tree index zero as specified below.
The public verification key is `pk = h(7 || s || top_root)`.
Place `pk` in the Register Script leaf before funding. The depth-one
control path in the vectors contributes one 32-byte sibling to the
witness. [Register leaf entry](register-script.md#entry-and-exit)

The message `M` is the 32-byte output of Register Script `SIGHASH 0`
at signature site `0xffffffff` for the spending transaction and
executing leaf. This commits to the annex when one is present.
[Transaction signatures](register-script.md#transaction-signatures)

### Chain and tree construction

For a leaf address `A` and lane `k`, use the chain prefix
`p = A || BE(1,k)`. The secret initial state is `F(K, tag || p)`
with tag 8 for a forest lane and 9 for an upper lane. Advance a state
from step `a` to `b` by applying `state = h(p || BE(1,j) || state)`
for `j = a, …, b−1`. Require `0 ≤ a ≤ b ≤ end`. The signer supplies
the state obtained by advancing from zero to the selected digit.
The verifier advances that state from the digit to `end`.

Each height-`b` Merkle tree has `2^b` leaves numbered from zero,
left to right. With the context `B` specified below, a parent at
height `v`, index `u`, is

```text
h(B || BE(2,v) || BE(2,u) || left || right)
```

Height zero contains the leaves. To verify a path, start at the supplied
leaf index. At each height from one through `b`, read one sibling,
placing it on the left when the current index is odd and on the right
when even. Divide the index by two, rounding down, to obtain the parent
index for the hash. Use the resulting node at the next height.

### Forest opening

The signature begins with `s` and a 16-byte salt. The signer sets the
first twelve salt bytes to the first twelve bytes of `F(K,10 || s || M)`.
Try `BE(4,c)` for the last four bytes in ascending order starting at
zero. For each trial compute `D = H(0 || s || salt || M)`. Use the first
salt for which all five codewords below pass. Exhaustion fails signing.
The verifier reads the supplied salt and enforces the codeword checks.

Set `position = bits(D,152,45)` and `Q = s || BE(8,position)`.
Process the five height-nine forest trees `j = 0, …, 4` in ascending order.

1. Set `i = bits(D,100+9*j,9)` and
   `d[k] = bits(D,20*j+5*k,5)` for `k = 0, …, 3`. Set
   `d[4] = 118 − sum(d[0..3])`. Require `0 ≤ d[4] ≤ 31`.
2. Set `B = H(13 || Q || BE(1,j))[:17]` and
   `A = 11 || B || BE(2,i)`. Open the five lanes in increasing
   order with digits `d[k]` and end step 31. Compute the leaf as
   `h(1 || A || endpoint[0] || … || endpoint[4])`.
3. Follow the nine siblings to obtain `root[j]`.

The leaf for this forest position is
`h(12 || Q || root[0] || … || root[4])`.

### Group of 64 forests

Divide `position` by 64. The quotient `g` is the group number and the
remainder is the forest's index in the group. Construct the height-six
tree over forest positions `64*g` through `64*g+63` in that order.
Its leaves are the forest hashes defined above. Use
`B = H(15 || s || BE(8,g))[:17]` for all of its Merkle parents.

The verifier reads six siblings and folds this forest's leaf into its
group root using the six low bits of the position. That root is the
child for upper layer zero. Set the current position to `g`.

### Upper openings

The layer heights in ascending order are 15, 15 and 9. For each layer
`l = 0, 1, 2` of height `b`, divide the current position by `2^b`.
Use the remainder as leaf index `i`. The quotient `t` is the tree
index in this layer and the position for the next layer. Set
`B = H(14 || s || BE(1,l) || BE(8,t))[:17]` and `A = 4 || B || BE(2,i)`.

1. Read a four-byte counter. Split the first 132 bits of
   `H(3 || A || child || counter)` into 33 four-bit unsigned digits, most
   significant first. Require their sum to equal 260. For this
   address and child the signer MUST use the first passing
   `counter = BE(4,c)`, starting at zero. Exhaustion fails signing.
2. Read 33 chain states in lane order and advance them to step 15.
   Compute the leaf as `h(5 || A || endpoint[0] || … || endpoint[32])`.
3. Read `b` siblings and reconstruct the Merkle root. Use this
   as the child for the next layer. After layer two require
   `h(7 || s || child) = pk`.

### Signature and Register Script

| Signature field | Encoding | Bytes |
| --- | --- | ---: |
| Public seed and salt | Two 16-byte fields | 32 |
| Five forest openings | Five chain states and nine siblings per opening | 1,120 |
| Forest group path | Six siblings | 96 |
| Upper layers zero and one | Four-byte counter, 33 states and 15 siblings per opening | 1,544 |
| Upper layer two | Four-byte counter, 33 states and nine siblings | 676 |
| **Total** | | **3,468** |

Concatenate the fields in order to form the first witness item. The
program, control block and optional annex follow.
Normal register exit enforces consumption of the entire signature.

Replace `<public_key>` with the 16 raw bytes of `pk` in the following 245-byte instruction body. Prepend `01 10 21 00` for the 249-byte `0xda` program. Bank 0 holds 33 fixed 16-byte endpoints.

```text
00100110d200132004100001023403982d086d02000450044a38436409023a43
0014039a0a0405041611031d0d3069031b060850030f3cca0001010b10ef0b0c
1f0f020930ac0a1f08bc050c160b10ef0b0c1f0f0209141710031109847f0608
092f071710031c0d8438043a06023404003a081611031f0004770608062f0750
025a3804310f0234040031081611041e00300469031406080c041a1104130907
0c9a0a000421ac0a0002ccff02010450200f3cca0001010b10ef0b0c0f0f0209
301710031509a0bc023012b0140c0606770608092f077706080f2f0717100317
0007c7ff10
<public_key>
```

### Five-layer profile for cold signing

For this profile set the key derivation domain to the ASCII bytes of
`Bitcoin/P2MR/WCT-fast/5x26/v1`. The 45-bit position, five bottom
openings, address encodings, hashes and final public-key check are as
specified above. Limit the signer's four-byte forest salt counter to
`0 ≤ c < 2^25`. If the search exhausts this range, signing fails.
The verifier applies the same bottom codeword checks as the three-layer
profile. The counter search limit applies to the signer.

Use the low position bit to select one of two forests and read one
group sibling. The five upper heights in signing order are 9, 9, 9, 9
and 8. At each upper opening read a two-byte big-endian counter,
26 chain states and the indicated number of siblings. Take the first
130 bits of `H(3 || A || child || counter)` as 26 five-bit digits
in order. Require their sum to equal 480. The signer tries two-byte
counters in ascending order and fails on exhaustion. Advance each state
from its digit to step 31, hash the 26 endpoints in order, then fold the
Merkle path as above. The highest layer has index four. This gives
`32 + 1,120 + 16 + 5 × (2 + 26 × 16) + 44 × 16 = 3,962` signature
bytes. Its 249-byte program starts with `01 10 1a 00`, reserving 26 fixed 16-byte endpoints. [Five-layer vector](demo/vectors/deque/wct-cold.json)

## Rationale

### Key-generation budget

Count each padded SHA-256 compression and both passes of HMAC. For these
short messages a fresh HMAC costs four compressions, including hashing
the inner and outer key pads. No pad or intermediate hash state needs
to be cached to attain this bound. Only the top tree is computed before
funding.

| Master secret to public verification key | Count | Compressions |
| --- | ---: | ---: |
| Master key and public seed derivations | 2 HMACs | 8 |
| Top tree context | 1 hash | 1 |
| Secret starts | 512 × 33 HMACs | 67,584 |
| Chain steps | 512 × 33 × 15 | 253,440 |
| Endpoint lists | 512 × 9 blocks | 4,608 |
| Internal parents | 511 × 1 block | 511 |
| Final public key | 1 hash | 1 |
| **Total** | | **326,153** |

Each upper leaf hashes a tag, 20-byte address and 33 endpoints.
Every 53-byte parent preimage fits in one SHA-256 block after padding.
The count is the same for all master secrets. It covers key derivation
through the signature public key. Constructing the vector’s depth-one
P2MR scriptPubKey from scratch costs another 13 compressions. The two
TapLeaf hashes use six and three, and TapBranch uses four, including
freshly hashing each tag. The total through the funding output script
is **326,166**. A fixed key-generation cost below
395,263 meets the numerical key-generation target in this SHA-256
accounting. Yukon meters oracle request blocks in its submitted RV64
programs. [Budget definition](https://github.com/Layr-Labs/shrincs.golf/blob/c6b04585b21696b6c6e74b82d114a3bcd08c503d/RULES.md#honest-experiment)

### Signing and verification work

At a given forest position the five tree roots are fixed by the master
secret. Signing and verification reconstruct the same position-specific
forest leaf for every valid salt and codeword that selects it. The group
root covers 64 such leaves, so visiting a different forest in that group
still gives layer zero the same child. Every upper Winternitz leaf signs
a fixed child. The signer's first-passing-counter rule reproduces the
same chain states on subsequent visits.

The earlier five-layer profile (repository revision `51bc7f6a`)
carried 165 upper chain states and five counters. This profile carries 99 states and three counters. Both carry
45 Merkle siblings above the selected forest. This saves 1,064 signature
bytes. The declared-bank verifier grows by 41 bytes. With both signatures in a single
stream item, the depth-one self-transfer saves **1,023 bytes**. The
recorded prototype used separate stream items and was **1,039 bytes**
larger than the current transaction.

A cold signer builds 64 forests of five height-nine trees, the 63
parents of the group tree, and three upper trees with 32,768, 32,768
and 512 leaves. Previously generated public nodes can be cached by tree
address. The unoptimized SHA-256 accounting used for key generation
charges 71,238,166 fixed compressions before searches, including all
chain starts, chain steps, leaf hashes, Merkle parents and key
derivations. This count includes the top tree rebuilt during signing.
Native implementations can share HMAC key-pad computations.

Under a uniform digest model the expected forest salt search is
`(2^20 / 100640)^5`, about 122,785 trials. The expected upper search
per layer is `2^132 / [x^260](1 + x + … + x^15)^33`, about 74.4
trials, where `[x^t]` denotes the coefficient of degree `t`. Each
forest trial adds two compressions and each upper trial adds one. The
resulting mean is about **71.48 million** compressions for cold signing.
The signed vector took 63,991 forest trials and 860 upper trials,
including the passing candidates. Its cold signer therefore uses
**71,367,008** compressions under this accounting. The earlier fast
vector took **2,292,584** compressions to sign from scratch. The
fixed tree work alone exceeds Yukon’s 3,744,996 signing budget.

Every accepted signature requires exactly 185 forest chain steps and
`3 × (33 × 15 − 260) = 705` upper steps. The 3,756-byte raw witness contributes 3,920 CU. With the 232-byte
tagged 4HALF program item the witness occupies 3,739 bytes and contributes
3,903 CU. Verification uses **2,979 ticks** under either presentation.
The declared-bank vector executes 474 instructions and 1,003 hash calls covering
1,034 compression blocks, excluding the separately charged transaction
digest.
[Work accounting](register-script.md#work-accounting)

### Cold signing with five radix-32 layers

Compared with the published five-layer radix-16 transaction, the new
profile saves **549 bytes per self-transfer**. Each upper opening
discloses seven fewer 16-byte states and has a two-byte counter.
The smaller top tree also brings key generation from 326,153 to
235,017 padded SHA-256 compressions. Every accepted spend executes
185 forest rounds and `5 × (26 × 31 − 480) = 1,630` upper rounds.
The 4,250-byte raw witness contributes 4,414 CU. The 229-byte tagged 4HALF
program item reduces it to 4,230 bytes and 4,394 CU. Verification uses
**4,536 ticks**.
The archived flat vector cost 6,109 under the earlier tariff
with per-selector rounding and a separate per-round charge. [Register tariff](register-script.md#work-accounting)

The cold signer builds two forests, four height-nine upper trees and
one height-eight top tree. At the reference implementation's prices,
this costs 3,030,060 fixed compressions including key derivations and
the disclosed starting states. Add two compressions for each forest
salt trial and one for each upper trial. The signed vector needed
2,807 forest trials and 2,850 upper trials in total, giving
3,038,524 compressions. The 3,891-byte transaction target remains
455 bytes below this transaction.

For a distributional comparison, model successive challenges as
independent uniform digests. Let `p_f = (100640/2^20)^5` and let
`p_u = [x^480](1 + x + … + x^31)^26 / 2^130`, where `[x^k]`
selects the coefficient of degree `k`. These give about 122,785 and
444 trials on average, respectively. Ignoring the finite cutoffs gives
an upper estimate of **3,277,853** mean signing compressions. For
`B = 3,744,996` and `t = 16 ln(2)/B`, an uncapped geometric search
of cost `c` per trial has moment
`M(p,c) = p / (exp(−tc) − 1 + p)` at this `t`. Thus

```text
log2 E[exp(tN)] ≤ (t × 3,030,060 + ln M(p_f,2) + 5 ln M(p_u,1)) / ln(2)
                < 14.830
```

The numerical threshold is 16. Under the same model, a union bound
over all 256-bit messages puts forest-counter exhaustion below
`2^-138` for a fixed key. Each upper address signs one fixed child.
There are `2^44 + 2^35 + 2^26 + 2^17 + 2^8` such addresses. Multiplying
this count by `(1 − p_u)^65536` bounds the chance of any upper-counter
exhaustion below `2^-168`. These are estimates for the stated
fresh-challenge model and padded SHA-256 cost. An accepted Yukon entry
requires exact RV64 images and proofs covering its oracle, termination,
verification and strong unforgeability. [Yukon rules](https://github.com/Layr-Labs/shrincs.golf/blob/c6b04585b21696b6c6e74b82d114a3bcd08c503d/RULES.md#honest-experiment)

### Can this family save 1,000 bytes under both Yukon budgets?

The target is a complete depth-one transaction of at most 3,891 bytes,
down from 4,891. Keep the five height-nine forest openings, 45 address
bits, 16-byte states, and 33 radix-16 chains per upper signature. Allow
the forest group and each upper tree to have different heights. With
`L` upper signatures the raw signature alone occupies

```text
32 + 5 × (5 + 9) × 16 + 45 × 16 + L × (4 + 33 × 16)
= 1,872 + 532 × L bytes.
```

Let `g` be the group height and `h_i` the upper heights, with
`g + sum(h_i) = 45`. To construct the siblings on a selected path,
the cold signer computes `2^g − 1` other forests and `2^h_i − 1`
other upper leaves at each layer. Each forest costs at least
`5 × 512 × 5 × 31 = 396,800` chain calls. Each upper leaf costs
at least `33 × 15 = 495`. These costs precede any charges for secret
derivation, endpoint hashes, parent nodes or searches.

For four upper layers and fixed `g`, making the upper heights differ
by at most one minimizes `sum(2^h_i − 1)`. Allowing a zero-height
layer gives the same lower bound for designs with fewer layers.

| Group height | Cheapest four upper heights | Chain calls for siblings alone |
| ---: | --- | ---: |
| 0 | 12, 11, 11, 11 | 5,066,820 |
| 1 | 11, 11, 11, 11 | 4,449,860 |
| 2 | 11, 11, 11, 10 | 4,736,580 |
| 3 | 11, 11, 10, 10 | 5,816,900 |
| ≥4 | Any | ≥5,952,000 from the forests alone |

Every case exceeds the signing budget even at one oracle block per
chain call. Thus the direct signer needs **at least five upper layers
and 4,532 raw signature bytes** in this family. A 3,891-byte transaction
requires changing the construction beyond its tree heights.

For example, with five layers and all other field widths retained,
shrinking the upper codewords would have to cut at least 47 of the
165 upper chain states. The 96 bytes outside the witness leave 3,795
bytes, of which 1,892 are already needed for the other signature fields
and five counters. That leaves room for at most 118 states even before
paying for the program, control block or framing. The historical Yukon
WCT5-H42 uses only 100 upper states, but its verifier takes 2,695 chain
steps across the forest and upper layers. A 3,795-byte physical witness contributes 3,959 CU by default, or
15,836 ticks. At one compression block per step those rounds alone take
at least 2,695 ticks, leaving at most 13,141 for other work. Determining
whether an exact translation fits requires the chain preimages and the
rest of the program to be costed together. [WCT5-H42 parameters](https://github.com/Layr-Labs/shrincs.golf/blob/407df772d59e7586c6afce77e397b6d68ee1a542/submission/ShrincsGolfCandidate/Wct5/Params.lean) ·
[Register work accounting](register-script.md#work-accounting)

Yukon bounds the exponential moment of each program's work. For each
secret and each of key generation and signing, it requires
`E[2^(16 N/B)] ≤ 2^16`, with budgets `B = 395263` and `3744996`,
respectively. Honest signing must also succeed on every message with
probability at least `1 − 2^-128` over the oracle. A large fixed cost
on successful runs violates the signing bound even when failed runs
are cheap. The earlier five-layer prototype's 2,292,584 compressions
on one message establish a measurement only. Yukon also checks
universal termination, verifier cost and strong unforgeability for
the exact submitted programs. Neither WCT prototype has that certificate.
[Honest experiment and security game](https://github.com/Layr-Labs/shrincs.golf/blob/c6b04585b21696b6c6e74b82d114a3bcd08c503d/RULES.md#honest-experiment) ·
[Certified upstream comparison](yukon-register-signatures.md#what-an-exact-port-costs)

## Security Considerations

A wallet MUST use the specified derivation domain for this profile.
Different fixed-sum digit vectors each have a coordinate below the
corresponding coordinate of the other. Knowledge of one opening
therefore does not give another solely by advancing all of its states.
This property describes one opening. Repeated forest positions or
selected leaves may expose additional states. Even under uniformly
sampled positions, a 45-bit address space has birthday collisions at
roughly `2^22.5` signed messages. Verifiers accept a supplied salt,
so this estimate alone gives no adversarial lifetime bound.

A concrete forgery bound must account for truncated 136-bit tree
contexts, 128-bit node hashes and the 128-bit public-key commitment,
as well as counter searches, repeated openings and multi-target queries.
Two positions in the same group share an upper child. Each forest
context is derived from its full position and tree number. The 45-bit
collision estimate applies to the position where the message is signed.
The six siblings bind that forest to its group root.

Both grouped profiles use the full 45-bit position to select the forest.
At **2⁴⁰ honest signing queries**, the probability that previous bottom
openings cover one fresh uniform raw challenge is below 2⁻¹³⁹ in the
ideal challenge model. At **2⁴³** it remains below 2⁻¹²⁹. These estimates
account for repeated bottom openings. A full forgery bound for either
profile remains open. [Coverage calculation](signature-lifetime-analysis.md#winternitz-code-trees)

This research profile has no established FIPS 205 equivalence or
certified signing lifetime. [Yukon security experiment](https://github.com/Layr-Labs/shrincs.golf/blob/c6b04585b21696b6c6e74b82d114a3bcd08c503d/RULES.md#security)

## Backward Compatibility

The template requires P2MR and the proposed Register Script leaf.
Activation of the host rules suffices for scripts using the specified
instructions and work tariff. Wallets select this profile and its key
derivation domain when constructing and spending an output.

## Verification

The grouped and cold-sign application tests reconstruct selected roots,
check transaction binding and replay the signed leaves for acceptance
and work. The interpreter documentation states the scope of the Lean
model. The signing-cost estimates and security arguments concern the
signature scheme. [Interpreter verification](register-script.md#verification) ·
[Grouped and cold-sign tests](demo/test_wct_fast.py)

## Reference Implementation and Test Vectors

Both deterministic examples spend a 100,000-satoshi input, paying 90,000 satoshis back to the same P2MR scriptPubKey with no annex. The grouped profile's transaction is 3,852 bytes and 4,134 WU. Its wtxid is `038651b94900506b625ae1ac712f608cafa3eafabf62f37e4af079e7f60aba7c`. The five-layer transaction is 4,346 bytes and 4,628 WU. Replay both using:

```sh
python3 demo/deque_signatures.py wct-fast wct-cold
```

[Grouped-profile signed spend](demo/vectors/deque/wct-fast.json) · [Five-layer signed spend](demo/vectors/deque/wct-cold.json) · [Historical signer benchmarks](demo/README.md#regenerating-the-fast-wct-vector)

## Copyright

This document is licensed under BSD-3-Clause.
