# GreatRSI and P2MR Register Script

The same 67-chain Winternitz layout takes 20,160 program bytes in
GreatRSI and 101 bytes in the RegScript prototype. GreatRSI emits
conditional hash sites for each possible step. RegScript runs one
chain instruction in a loop. Both signatures include 2,144 bytes of
chain states. The study uses GreatRSI at `15c11f7` and RegScript at
`4387da09`. The comparison with reusable GSR macros uses a separate
SHRINCS fixture.
[GreatRSI](https://github.com/jonasnick/GreatRSI/tree/15c11f7a796fd2140a43701ee78dbf2b6c45f4ec) ·
[GSR comparison](gsr.md) · [Current suite measurements](../README.md#measured-sizes)

## One-time spending paths

All sizes are bytes. The last column includes the signature, other
arguments, program, framing and depth-one control block for one input.
It excludes transaction base bytes.

| One-time construction | Chains × state bytes | Program | Raw signature | Depth-one witness |
| --- | ---: | ---: | ---: | ---: |
| GreatRSI, radix 16 | 67 × 32 | 20,160 | 2,144 | 22,474, projected P2TR framing |
| Historical Register Script, radix 16 | 67 × 32 | 101 | 2,144 | 2,316 without annex |
| Register Script draft, radix 32 | 26 × 16 | 86 | 432 | 573 |
| Register Script study, radix 64 | 22 × 16 | 86 | 368 | 509 |

We built GreatRSI with its pinned Lean version, 4.13.0-rc3, and generated
a fresh key, program and signature for its README digest (`ab` repeated
32 times). Its verifier accepted the witness and rejected it on a changed
digest. The CLI emitted **2,245 bytes of arguments**. These contain the
item count, 68 one-byte lengths, a 32-byte challenge and 67 chain states.
The 22,474-byte estimate adds the measured program, its three-byte length
and a 65-byte P2TR control block with a one-byte length. The item count
still fits in one byte. GreatRSI takes the digest as a CLI argument.
The local rows execute against a constructed P2MR transaction and use
33-byte depth-one control blocks. [GreatRSI CLI and serialization][cli] ·
[BIP 341](https://github.com/bitcoin/bips/blob/master/bip-0341.mediawiki#script-validation-rules) ·
[Radix-32 vector](../demo/vectors/compact_wots_deque_spend.json) ·
[Radix-64 vector](../demo/vectors/deque/wots-0e.json)

**Holding the signature size fixed** takes the witness from 22,474 to
2,316 bytes, a factor of 9.7. GreatRSI emits 18,626 bytes just for
the 67 chain bodies and their stack setup. It encodes 1,005 conditional
chain hash sites and one final endpoint hash. On the README digest,
555 chain hashes execute during verification. The historical register
program encodes the loop over 67 lanes once and uses one scalar `CHAIN`
instruction in its body. Its addressed round function, endpoint commitment
and transaction binding also differ. This measures two implementations
of the same one-time geometry. [GreatRSI builder][builder] ·
[GreatRSI Winternitz construction][wots]

The historical program and signed fixture are available with
`git show 78774b3a:bip-pq-suite/demo/one_time_wots.py` and
`git show 78774b3a:bip-pq-suite/demo/vectors/one_time_wots_spend.json`.
Replaying the archived signature under the historical tariff consumed 1,324 work
units for 465 rounds and 61 nonempty chains. This program and its 2,176-byte stream occupy
2,316 witness bytes without an annex.
The price in that replay was 798 fixed units plus one per round
and one per nonempty chain. Its three checksum digits bound the round
count at 990, so at most 1,855 units are needed and the witness funds
2,887. The original archived draft used a different tariff.
[Current chain tariff](../register-script.md#work-accounting)

**Changing the signature construction** takes the witness from 2,316 to
573 bytes. The raw signature falls from 2,144 to 432 bytes. The draft
uses a 16-byte randomizer, 26 addressed 16-byte states and a fixed digit
sum that eliminates separate checksum chains. It averages 10,408
randomizer trials per signature, then every valid signature costs 263
chain rounds to verify. GreatRSI signs directly with a checksum and
32-byte states. The 509-byte study raises the expected search to about
789 million trials. All three designs require retirement on the first
signature, including a signature that never confirms. Concrete quantum
and multi-key bounds for the compact profiles remain open.
[One-time draft](../one-time-wots.md#security-considerations) ·
[Parameter study](../compact-wots-study.md)

## What an exact port would require

| Operation | GreatRSI | Published Register Script |
| --- | --- | --- |
| Winternitz round | XOR the state with a round mask, then hash the seed and masked state | `XOR` computes the 32-byte masked state. A vector `HASH` of the seed and that state computes the exact upstream round. |
| Public-key check | Concatenate 67 endpoints and compute one SHA-256 over 2,144 bytes | `JOIN` allows 520 output bytes. The historical `HASH` accepted up to 64 segments totaling 1,024 bytes. Current [`SHA256STREAM`](../register-script-introspection.md#streaming-sha-256) can absorb all 67 endpoints across calls. The historical verifier hashes groups of 32, 32 and 3 endpoints, then commits to the groups and seed. |
| Transaction binding | A CAT-based fixed-generator Schnorr check binds the supplied challenge. The Lean model specializes verification to `R = P = G` and omits the BIP 340 challenge tag. | `SIGHASH` derives the digest from the spending transaction, spent outputs, annex, selected TapLeaf and signature site under the selected BIP 341 flags. |
| Output commitment | P2TR. GreatRSI's PQ argument assumes a future soft fork disabling key-path spending. | Proposed P2MR commits directly to the Merkle root. A single-leaf output commits directly to the TapLeaf hash. |

The flat final digest still needs all 2,144 endpoint bytes in one
SHA-256 preimage. The current `SHA256STREAM` can hash the endpoints
in order across multiple calls. Grouping them as in the historical
verifier changes the public-key commitment.
The 101-byte program measured above uses addressed `CHAIN` rounds.
[GreatRSI builder][builder] ·
[Schnorr model][schnorr] · [Upstream security assumptions][upstream] ·
[Register instructions and limits](../register-script.md#instructions)

## What the rest of the suite adds

GreatRSI's Lean model lets a reader compare a functional Merkle-root
calculation with generated stack code and run both on the same leaves.
Its theorem file includes unfinished proofs. Its signing CLI covers
one-time Winternitz. The FIPS 205, WCT and RING figures below come
from the P2MR suite and count raw programs. [Merkle builder and checks][merkle] ·
[Proof development][theorems]

| Application or experiment | Suite result and tradeoff |
| --- | --- |
| Standard SLH-DSA-SHA2-128s | A 157-byte program verifies the standard 7,856-byte Pure signature. Its 8,052-byte witness funds every valid signature without an annex. The standard's security claim covers up to 2⁶⁴ signed messages. [FIPS verifier](../slh-dsa-sha2-128s-script.md) · [Security argument](../fips205-reduction.md) |
| Two-branch wallet and delegation | A fresh one-time key and reusable FIPS recovery key give 573- and 8,052-byte spending paths in one output. Independently, an earlier authorized input can cover later inputs that select a committed subtree. Each additional depth-one delegation witness uses 36 or 37 bytes for the empty or one-byte selector. [Hybrid](../p2mr-hybrid-signatures.md) · [Delegation and host assumptions](../scoped-authorization-delegation.md) |
| Certified directory | Enrolling 360 KiB of reusable public data reduces the signature to 7,440 bytes and the required witness to 7,824 bytes. Enrollment uses 65,536 signatures from the parent key's allowance. [Directory](../compact-slh-signatures.md) |
| Succinct and fast Winternitz code trees | The radix-128 succinct profile yields a 192-byte program and 2,655-byte witness. Grouped and cold-signing profiles yield 3,718- and 4,212-byte witnesses with different signing costs. The local profiles have open full-scheme forgery bounds. The accepted 2,844-byte Yukon result is a separate upstream signature and certificate. [Succinct profiles](../yukon-register-signatures.md) · [Fast profiles](../fast-wct-signatures.md) · [Lifetime analysis](../signature-lifetime-analysis.md) |
| Layered RING | A 532-byte verifier and 2,526-byte signature give a 3,099-byte witness. Cold key generation and signing exceed the Yukon budgets. The proposed key lifetime remains unestablished. [RING](../layered-ring-signatures.md) |
| Policy and classical ECC | The draft composes timelocks, hashlocks, Schnorr thresholds and recovery paths with the signature programs. Register Script verifies x-only Schnorr signatures on registered and explicit curves. The registered P-521 check costs 3,000 ticks. The signed transaction with the initial P-521 selection weighs 625 WU before the compute surcharge and 976 WU after it. [Policy](../register-script.md#signed-spending-policy-examples) · [Curve BIP](../register-curves.md) · [Signed spends](../register-curves.md#reference-implementation-and-test-vectors) |

## What the sizes establish about the VM

Our own FIPS experiments give a closer comparison between stack and
register designs. For the **same 4,135-byte expanded stack program and
public key**, static repeats took 387 bytes, local literal macros 326
and prior-byte copies 330. The current register program verifies the
same standard in 157 bytes. The compact stack variants already use
addressed hashing and bit extraction. The 20,160-byte observation
describes GreatRSI's particular unrolled generator. It provides no
lower bound for stack Script, or for a different GSR compiler.
[Matched stack encodings](compact-fips205.md#literal-macros-and-prior-byte-copies) ·
[Register and stack design history](opcode-design-space.md)

Both the GreatRSI program and the register leaf can be supplied by the
spending input alone. Our earlier block-local prefix idea would also
have involved relay and block assembly. Register loops obtain the
repetition saving within each committed program. Scoped delegation
shares a successful authorization across inputs of the *same*
transaction, a different saving from compressing verifier bytes.
[Compression design history](compressed-tapleaf.md#motivation) ·
[Delegation](../scoped-authorization-delegation.md)

The later Great Script Restoration draft also pursues a broader
programming model than the GreatRSI prototype exercises. It permits
4,000,000-byte stack items, up to 8,000,000 stack bytes in total, and
unsigned arithmetic on large values. Register Script specifies 520-byte
values and 64-bit word arithmetic with both halves of a product. A GSR
companion sketches a variable operand count for designated instructions
such as `SHA256`, along with elliptic-curve point operations. Register
`REPEAT` runs a bounded, multi-instruction body with an ordinal. These
choices favor different programs even before choosing a tariff.
[GSR restoration draft][restoration] · [GSR companion draft][companion] ·
[Register instruction semantics](../register-script.md#instructions)

Bitcoin block capacity and validation time require a separate comparison.
The GreatRSI interpreter omits the GSR variable-operation budget. The
later GSR draft specifies a **transaction-wide** pool of 10,000 varops
per weight unit. The historical register draft gave each input 656 plus
four times the serialized witness bytes and charged executed loop bodies,
operand handling and hash work. Its FIPS upper bound was 7,701 of 33,544
available units. The [current draft](../register-script.md#work-accounting)
retains that formula and permits an absolute input allowance, counting
excess work toward effective weight. The 157-byte verifier needs at
most 12,278 of the 32,864 default ticks at depth one. The two VMs
price different operations. Neither a throughput ratio nor a
comparison of worst-case validation time
follows from the 38.7× one-time witness-size ratio.
[GreatRSI limitations][upstream] · [GSR varops draft][varops] ·
[Register block-cost analysis](../validation-dos-audit.md)

[builder]: https://github.com/jonasnick/GreatRSI/blob/15c11f7a796fd2140a43701ee78dbf2b6c45f4ec/GreatRSI/ScriptBuilder.lean#L68-L173
[cli]: https://github.com/jonasnick/GreatRSI/blob/15c11f7a796fd2140a43701ee78dbf2b6c45f4ec/Main.lean#L48-L105
[companion]: https://github.com/rustyrussell/bips/blob/68125328504930d8f5efdd594f600749ce75f130/bip-unknown-covenant-support-opcodes.mediawiki#L35-L58
[merkle]: https://github.com/jonasnick/GreatRSI/blob/15c11f7a796fd2140a43701ee78dbf2b6c45f4ec/GreatRSI/ScriptBuilder.lean#L9-L44
[restoration]: https://github.com/rustyrussell/bips/blob/68125328504930d8f5efdd594f600749ce75f130/bip-unknown-script-restoration.mediawiki#L17-L47
[schnorr]: https://github.com/jonasnick/GreatRSI/blob/15c11f7a796fd2140a43701ee78dbf2b6c45f4ec/GreatRSI/Schnorr.lean#L6-L22
[theorems]: https://github.com/jonasnick/GreatRSI/blob/15c11f7a796fd2140a43701ee78dbf2b6c45f4ec/GreatRSI/theorems.lean#L7-L99
[upstream]: https://github.com/jonasnick/GreatRSI/blob/15c11f7a796fd2140a43701ee78dbf2b6c45f4ec/README.md
[varops]: https://github.com/rustyrussell/bips/blob/68125328504930d8f5efdd594f600749ce75f130/bip-unknown-varops-budget.mediawiki#L50-L70
[wots]: https://github.com/jonasnick/GreatRSI/blob/15c11f7a796fd2140a43701ee78dbf2b6c45f4ec/GreatRSI/Winternitz.lean#L6-L113
