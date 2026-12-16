# Annex-free layered-ring signatures

These historical measurements compare ways to connect a layered-ring
signature to a public key. In the two-layer design, a smaller verifier
cut the witness from 3,259 to **3,157 bytes** at depth one. The
three-layer alternative uses a **3,760-byte** witness and takes about
one thirty-second as many upper-tree chain rounds when signing from
scratch. The current RING draft uses a 3,165-byte raw witness.
[Current RING application draft](../layered-ring-signatures.md)

## Signed spends

Each row is a signed P2MR input. The work and SHA-256 compression counts
come from replaying its verifier. The witness includes the signature,
program, control block, framing and any annex.

| Upper Winternitz profile | Program | Signature | Annex payload | Signed witness | Work used | SHA-256 blocks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Radix 64, three height-11 layers | 681 B | 2,562 B | 1,411 B | 4,698 B | 4,354 | 1,660 |
| Radix 16, three height-11 layers | 677 B | 3,042 B | 0 B | 3,760 B | 3,876 | 895 |
| Radix 16, heights 17 and 16, earlier verifier | 692 B | 2,526 B | 0 B | 3,259 B | 3,400 | 773 |
| RING draft, heights 17 and 16 | 590 B | 2,526 B | 0 B | **3,157 B** | 3,262 | 773 |

### Three Winternitz layers

The three-layer radix-16 signer hashes the child root and counter with
the WOTS address, reads all 128 digest bits as 32 nibbles, and accepts
a sum of 336. Verification completes exactly `32 × 15 − 336 = 144` chain
rounds per upper layer. The radix-64 profile uses
`22 × 63 − 985 = 401`. Over three layers this saves 771 upper chain
rounds. The 30 extra 16-byte chain states add 480 signature bytes.
Under independent uniform hash outputs the radix-16 signer needs
about 68,766 counter trials per layer. The exact mean is
`16^32 / [x^336](1 + x + … + x^15)^32`, where `[x^336]` denotes
the coefficient of that power.

The three-layer radix-16 witness funds **15,696 work units**. Its 45 depth digits
form nine blocks of sum eight, so finishing the disclosed ring chains
always takes 72 rounds. The verifier also runs four rounds on its own
node at each of the 44 steps. Only two charges depend on the route.
Wrapping an index modulo 16,381 costs one extra instruction per step.
A parent index of zero serializes to the empty ScriptNum, shortening
the parent hash preimage to 55 bytes and saving one SHA-256 block.
The signed radix-16 example wraps 18 times and visits no zero-index
parent. At most 44 steps can wrap, so every route costs at most
`3,876 − 18 + 44 = 3,902` units, leaving at least **11,794 units**
without an annex.

### Two Winternitz layers

A height-17 lower tree and height-16 upper tree cover the same
`2^33` bottom keys. Removing one Winternitz opening saves 516
signature bytes (32 chain states and a four-byte counter). All
33 Merkle siblings remain. With target sum 320, the verifier completes
exactly `2 × (32 × 15 − 320) = 320` upper chain rounds. The expected
counter search is about 7,667 trials per layer.

The earlier two-layer example wraps 26 times and visits no zero-index
parent. Its upper bound is `3,400 − 26 + 44 = 3,418` work units.
The draft generates the 25 base-five digit pairs with two loops,
combines fixed-width fields directly and uses the existing chain
and index checks. Its signed route wraps 20 times and visits no
zero-index parent. The upper bound is `3,262 − 20 + 44 = 3,286`
of the 13,284 units funded by the witness. Starting at node 16,380 and always taking
the left child keeps the parent at 16,380. Every sibling calculation
wraps, and every parent hash uses two compression blocks.

The tradeoff is the cost of building much larger trees. Building the
height-16 public root runs `2^16 × 32 × 15 = 31,457,280` upper chain
rounds. Rebuilding both trees from the secret when signing takes
94,371,840 such rounds. The corresponding counts for three height-11
trees are 983,040 for the public root and 2,949,120 for rebuilding
all three trees. These exact counts exclude PRFs, Merkle hashes,
Winternitz openings, counter searches and the bottom ring.

Replay the draft with `python3 demo/layered_ring.py`.
Replay the three-layer study spend from the repository root with
`python3 demo/layered_ring.py --profile radix16`. Select
`--profile two-layer` for the 692-byte study program. Adding
`--generate` derives the public root and signs the example using the
deterministic test key. [Signed three-layer spend](../demo/vectors/studies/layered_ring_radix16_spend.json) · [Signed two-layer spend](../demo/vectors/studies/layered_ring_two_layer_spend.json) · [Verifier](../demo/layered_ring_program.py) ·
[Signer](../demo/layered_ring_signer.py)

## Security assumptions

All the profiles use the same bottom graph and challenge distribution.
The digest selects a 33-bit bottom-key address, the start node, all
44 branch bits and nine independently sampled depth blocks. Each
accepted block is uniform over the 320 five-digit sequences in
`0..4` that sum to eight. The retry threshold also enters the
published coverage estimate and is the same in all three profiles.

At each upper address the signer authenticates a single child root.
Use a dedicated key and fixed public seeds for each profile. The
fixed digit sum makes distinct valid WOTS codewords incomparable.
Extending any chain increases its coordinate, so reaching a different
valid codeword would also require decreasing another coordinate.
The paper's estimate concerns bottom openings computable from earlier
disclosures in a forward-hashing model. It uses an approximate
full-size coverage count and supplies no concrete forgery reduction
for these Bitcoin profiles. [Construction and limitations, §§3, 6–7](https://github.com/bramcohen/layered-ring-hash-signatures/blob/a7f50dd6cb7350d2795037260483747396971be1/paper/ring-fts.tex)

## Cost of the offset table

The signing-heavy (8×) layered-ring profile has 44 steps and 16,381
nodes per layer. At layer `i` the right child is offset from the left
by `2^(-i) mod 16381`. The verifier walks from layer 43 back to layer
zero. These offsets depend only on the profile. The program commits to
all 44 as two-byte big-endian values and reads one with an indexed
`SLICE` in each loop iteration. The signer still follows the
message-selected path and supplies a two-byte terminal-index hint. The
program checks the hint by recovering the start selected by TapSighash.
This Bitcoin instantiation fixes its own hash addresses, digest encoding
and witness order. A signing key uses one fixed pair of public seeds so
that each upper Winternitz address signs a single child root.
[Original paper, §3](https://github.com/bramcohen/layered-ring-hash-signatures/blob/a7f50dd6cb7350d2795037260483747396971be1/paper/ring-fts.tex)

On the earlier ScriptNum ISA, holding the challenge, route, hash inputs and other program choices
fixed, substituting the table for modular doubling **adds 74 program
bytes and saves 58 work units**. The literal data takes 88 bytes.
Replacing the initial offset and the instructions that compute the next
one accounts for the net program size. In the old loop, 44 updates and
22 modular corrections cost 154 units. The 44 indexed reads cost 88.
Loading the larger constant costs 10 more units, and the shorter loop
body saves 2 on entry. No extra signature data is required.

The signed study also retains the earlier changes that reuse hash
address prefixes and decode pairs of base-five digits in one lookup.
Changing the program changes the TapLeaf and sighash, so the two signed
examples below follow different routes.

| Measured spend | Program bytes | Argument bytes | Witness before annex | Funded witness | Work | SHA-256 blocks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Historical prototype, runtime doubling (original framing) | 579 | 2,562 | 3,190 | 5,181 | 4,587 | 1,660 |
| Precomputed offsets, revised walk and decoder | 685 | 2,562 | 3,288 | 4,702 | 4,239 | 1,660 |

These measurements used the earlier ScriptNum ISA and its work tariff.
The fixed-word reference spend above retains the 1,411-byte annex.
Replay its published vector with
`python3 demo/layered_ring.py --profile reference` or add `--generate` to
derive the key, sign the transaction and emit the complete vector.
[Program](../demo/layered_ring_program.py) · [Signer](../demo/layered_ring_signer.py) ·
[Signed P2MR spend](../demo/vectors/studies/layered_ring_spend.json)

## Operand pricing alternatives

A vector instruction reads `q` selectors from its program. A register
selector contributes one piece of data. A stack-group selector can
contribute several. Let `k_i` be the number of pieces selector `i`
contributes, `m = sum(k_i)`, and `U(n) = ceil(n/8)`. Only the vector
traversal fee varies in the comparison below. All cases retain
the existing prices for instruction dispatch, hashing, copying bytes
and other operations.

| Vector traversal rule | Four register selectors | Work for the radix-64 reference spend |
| --- | ---: | ---: |
| Earlier per-selector rule, `U(q) + sum(U(k_i))` | 1 + 4 = 5 | 4,729 |
| Study tariff, `U(q) + U(m)` per instruction | 1 + 1 = 2 | 4,239 |
| Keep the rounded selector fee and charge exact eighths for pieces, `U(q) + m/8` | 1 + ½ = 1½ | 4,087¾ |
| Charge exact eighths for selectors and pieces, `(q + m)/8` | ½ + ½ = 1 | 3,932⅝ |

The draft keeps a whole-unit balance. As each selector is expanded,
the interpreter can debit `U(m_after) − U(m_before)` before moving
the selected pieces. The count starts at zero for each instruction.

Under the historical tariff the unpadded witness funded 3,859 units.
The study saved 488 units on
this signed trace, leaving a 382-unit shortfall at that witness size.
The last two rows show what fractional accounting across instructions
would have cost on the same trace.
[Register Script work accounting](../register-script.md#work-accounting) ·
[Aggregate cost analysis](../validation-dos-audit.md)
