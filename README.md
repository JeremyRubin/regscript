# Register Script for Bitcoin

Register Script proposes a way to verify post-quantum signatures in
Bitcoin spending programs. One Pay-to-Merkle-Root (P2MR) output can
offer a 573-byte witness with a fresh one-time key and an 8,052-byte
standard SLH-DSA path for transaction replacement or backup recovery.
The wallet commits to both verifiers when it funds the output. Nodes
run either program with the same instruction set and charge its work
against that input’s budget. [Two-branch policy](p2mr-hybrid-signatures.md)

## Website and playground

- [Step through the hashlock](https://jeremyrubin.github.io/regscript/playground.html?example=hashlock)
  or [read the three instructions](web/editor/reference.md).
- [Browse the draft BIPs](#drafts) to see which proposals change node
  validation and which describe wallet or signer behavior.
- [Replay a signed spend locally](demo/README.md) or
  [embed the C verifier](interpreter/README.md#embedding-the-vm).
- [Check the Lean proofs](lean/README.md#coverage-of-the-current-release)
  or [build the site locally](web/README.md).

The implementation is available for testing. Using it on Bitcoin would
require activation of Pay-to-Merkle-Root (P2MR) and Register Script.
[Pay-to-Merkle-Root](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki)

## Drafts

The **Specification** sections of the consensus drafts define the proposed
validation rules. Application drafts describe wallet and signer behavior.
The [C integration guide](interpreter/README.md#embedding-the-vm) explains
how to supply transaction data, memory and callbacks. The
[research studies](studies/README.md) compare designs, including retired
encodings whose measurements require the cited Git revisions.
[Browse the draft summaries](https://jeremyrubin.github.io/regscript/guide/index.html)

### Program execution and encoding

| Draft | Layer | What it specifies |
| --- | --- | --- |
| [P2MR Register Script](register-script.md) | Consensus (soft fork) | A new leaf version with instructions for writing signature verifiers and a work budget for running them |
| [Compact Zstd for P2MR](p2mr-program-compression.md) | Consensus (soft fork) | Send a program raw or compressed under the same output commitment, except for raw-only Tapscript |
| [Wide REPEAT](register-script-widerepeat.md) | Consensus (soft fork) | Run a loop body longer than 255 bytes, still with at most 256 iterations |

The [transaction fields and streaming SHA-256 rules](register-script-introspection.md)
are part of Register Script. They cover `TXGET`, `LOADPATH`, `PATH TAPBRANCH`,
`TRIM`, `SHA256STREAM`, framed vectors and direct `CHAIN` inputs.
The [signed fee limit](https://jeremyrubin.github.io/regscript/playground.html?example=fee-limit)
uses [`SPENDING_TOTAL` and `TX_FEE`](register-script-introspection.md#transaction-totals)
to cap the transaction fee at 1% of the value spent.
[Host integration](interpreter/README.md#transaction-fields-and-hashing) ·
[Native timings](studies/pricing/extensions.md)

### Hashes and signature verification

| Draft | Layer | What it specifies |
| --- | --- | --- |
| [Register Script curve instructions](register-curves.md) | Consensus (soft fork) | `LOADCURVE` selects a named or explicit domain. `BIP340SCHNORRVERIFY` requires the expected verdict for an x-only signature over a 32-byte message. |
| [Legacy Cryptographic Hashes for RegScript](register-script-legacy-hashes.md) | Consensus (soft fork) | Optional `0xda` upgrade for RIPEMD-160 and SHA-1, with Bitcoin HASH160 composed from SHA256 and RIPEMD-160 |
| [Standard SLH-DSA-SHA2-128s](slh-dsa-sha2-128s-script.md) | Applications | A 157-byte program that checks a standard signature on the transaction digest |
| [Certified subtree directory](compact-slh-signatures.md) | Applications | Save 416 signature bytes per spend by enrolling 512 subtrees before funding |
| [Compact one-time Winternitz](one-time-wots.md) | Applications | A 573-byte witness with a key the wallet retires before signing |
| [Succinct stateless signatures](yukon-register-signatures.md) | Applications | A 2,424-byte Winternitz code tree signature and signed comparison profiles |
| [Grouped Winternitz code trees](fast-wct-signatures.md) | Applications | Add 494 signature bytes to cut signing work from about 71.7 million to 3.56 million SHA-256 compressions on the recorded examples |
| [Layered-ring signatures (RING)](layered-ring-signatures.md) | Applications | A 532-byte program that checks a signature over a path through a ring of hash chains |

### Wallet spending and recovery

| Draft | Layer | What it specifies |
| --- | --- | --- |
| [Two-branch P2MR signatures](p2mr-hybrid-signatures.md) | Applications | A wallet policy with one fresh Winternitz key and a reusable standard SLH-DSA recovery key |
| [Two-branch SHRINCS signatures](shrincs-signatures.md) | Applications | Stateful BXMSS-8 spending and a stateless fallback under one P2MR root |

### Sharing authorization

| Draft | Layer | What it specifies |
| --- | --- | --- |
| [Scoped authorization delegation](scoped-authorization-delegation.md) | Consensus (soft fork) | An earlier input can authorize later inputs by spending through the subtree they request. [BIP discussion](https://github.com/bitcoin/bips/pull/2435) |

### How the consensus proposals fit together

Register Script and delegation follow BIP 360’s rule for single-leaf
outputs. The node checks the TapLeaf hash directly against the output,
then applies the leaf’s spending rules. The Stwo comparison and the
source input in the delegation example use depth zero. The application
size table below uses paths with one sibling hash (depth one).
[BIP 360 depth-zero change](https://github.com/bitcoin/bips/pull/2388) ·
[Delegation vector](scoped-authorization-delegation.md#test-vectors)

Register Script and [delegation](scoped-authorization-delegation.md#backward-compatibility)
can activate after BIP 360. A delegating output must opt in at funding.
An existing P2MR output can serve as its authorization source.

[Compression before leaf dispatch](p2mr-program-compression.md#backward-compatibility)
changes P2MR authentication and must activate with BIP 360 if adopted.
A separate [opt-in hash leaf](p2mr-program-compression.md#opt-in-hash-leaf)
could add compression later.

The common authentication rule tries the raw commitment first.
Tapscript must authenticate raw. Unassigned versions retain compression
for future upgrades. Compact Zstd uses the entire decoded prefix for
matches through 128 KiB. Larger programs use a 16 KiB match window and
a schedule for 64 slots of 2 KiB each. Register Script checks
[execution reads](register-script.md#execution-page-reads) and uses the
physical witness size for its default allowance. Each input spends only
its own ticks. A declaration above the default adds the difference to
[effective block weight](register-script.md#work-accounting).
[P2MR program compression draft](p2mr-program-compression.md)

The separate [Wide REPEAT draft](register-script-widerepeat.md) adds a
three-byte body length for loops that need more than 255 body bytes.

## Signing at different positions

`SIGHASH r2 DEFAULT|CODEPOSITION;` commits to this instruction's decoded
byte offset. Calling the same routine twice reuses that offset. See
[Separating signature messages](register-script.md#separating-signature-messages)
and the [two-role example](web/wasm/signature-labels.reg) for how to bind
each call to its own message.

### Alternative designs

In the [2019 Tapscript discussion](https://www.learnbitcoin.com/archive/t/2019/signing-checksig-position-in-tapscript),
Russell O’Connor proposed signing the position of every signature check
to prevent copying a signature between checks. In Register Script the
program constructs the message before it verifies the signature. It can
feed one digest to several checks or pass a digest into a shared routine.
That makes `SIGHASH` the point where the program can choose whether to
bind a location. The choice costs one bit in the existing operand.

Use distinct leaves for separate spending paths, `CODEPOSITION` for
distinct instructions in one leaf, and a checked label when two calls
to the same instruction must authorize different actions. The BIP
[compares the alternatives](register-script.md#why-make-position-optional).

## Lean proof system

[How Lean checks the RegScript binary](posts/checking-the-regscript-binary.md)
follows a six-block hashlock from the spending rules through generated
C to the return register of the compiled RISC-V verifier at `837759d68`.

For the current `0xda` verifier, Lean checks the
[instruction rules and C handlers](register-script-introspection.md#verification).
Sail checks the linked RV64 instructions and Unicorn exercises the
binary. Both use the [same image digest](lean/RegScript/RV/Verifier/current.sha256).
The [proof guide](lean/PROOF_TRUST.md#extended-instructions)
explains the remaining assumptions.

The [active model check](lean/README.md#replay-current-spend-fixtures)
compares native C, public Lean, Base, scheduled execution and packed
Nano on the same signed spends. It checks the full receipt and whether
the scanner returned early at a SUCCESS marker. The feature tour must
execute 265 instructions. [Lean checks](lean/CheckActive.lean) also tie
the receipt proofs and symbolic witness predicate to public execution.
The [physical model](lean/RegScript/CSource/Physical/README.md) rereads
program bytes and checks the native frame stack for main, direct calls
and batches. Its receipt proof assumes available workspace.

The [return proofs](lean/PROOF_TRUST.md#public-verifier-execution)
compare both public RV64 entries with the active model. They cover the
verdict and optional receipt, plus the remaining balance at the pooled
entry. The caller supplies resident memory, the specified host
services and authenticated transaction data. The [decoder proofs](lean/PROOF_TRUST.md#compact-zstd-in-the-release-image)
cover four entry points in the same linked image.

| Review question | Where to start |
| --- | --- |
| How do branches become circuits? | [Symbolic joins and clocked NanoBase](posts/clocking-nanobase.md) |
| What are the main theorems? | [Headline](lean/RegScript/Headline.lean), [RV64](lean/HeadlineRV64.lean) and [proof map](lean/RegScript/README.md) |
| Which rules does Lean check? | [Release proofs and formal model](lean/README.md#coverage-of-the-current-release) |
| Which bytes run on RV64? | [Current image check](lean/check_rv64.py) and [linked verifier proofs](lean/PROOF_TRUST.md#linked-rv64-verifier) |
| What must the node supply? | [Host contracts](lean/PROOF_TRUST.md#public-verifier-execution) and [resident execution](interpreter/README.md#embedding-the-vm) |
| Which page schedules fit? | [Placement theorem](lean/RegScript/PageSchedule.lean) and [reference host](demo/register_validation.py) |
| How can I check the proof dependencies? | [Build targets and graph report](lean/README.md#find-the-proof-you-want-to-check) |

The [earlier wallet proof](https://jeremyrubin.github.io/regscript/proving-safety.html#certificate)
uses the verifier at `e93dc658`. Follow the [historical build instructions](lean/README.md#reproduce-the-previous-complete-c-source-theorem)
to reproduce it.

## Transaction introspection costs

The vault trigger and withdrawal total **763 raw witness bytes**
or **722 bytes** with compact Zstd on the trigger.
The published Tapscript pair totals **316 bytes** for the corresponding
inputs. Each cell below shows **raw program bytes + other witness bytes =
total bytes**. The estimates for template digests use the earlier flat
encoding.

| Spend | RegScript today | Tapscript comparison | Flat template-digest projection |
| --- | ---: | --- | --- |
| Vault trigger | 280 + 239 = 519 | 41 + 170 = 211 with `OP_VAULT` | 451 + 246 = 697 for CTV, 479 + 246 = 725 for APOAS |
| Delayed withdrawal | 103 + 141 = 244 | 37 + 68 = 105 with CSV and CTV | **40 + 37 = 77** with CTV, or with APOAS before an input-count check |
| Vault recovery | 106 + 141 = 247 | 34 + 69 = 103 with `OP_VAULT_RECOVER` | 181 + 148 = 329, flat encoding |
| Counter with state in the output commitment | 166 + 110 = 276 | 20 + 38 = 58 for a single-leaf CCV counter | — |
| Counter with state in a second output | 131 + 149 = 280 | 446 + 239 = 685 for the published `OP_CAT` caboose | — |

In the flat encoding, the CTV sketch would reduce the two spends from
1,107 to 774 bytes. The withdrawal alone would save 28 bytes against
the Tapscript withdrawal with CSV and CTV.
[Vault comparison and NOINPUT sketch](web/editor/introspection.md) ·
[Execution costs and sizing assumptions](web/editor/introspection-notes.md#script-size-and-cost) ·
[OP_VAULT test transactions](https://gist.github.com/jamesob/ad7e9b7096388eb0c8bfd34715bb87e9) ·
[BIP 443](https://bitcoin.org/bip/443/) ·
[OP_CAT signet counter](https://github.com/Bitcoin-Wildlife-Sanctuary/covenants-examples/blob/main/src/counter/SIGNET.md)

## Standard FIPS-205 spend

The 157-byte SLH-DSA-SHA2-128s program embeds the two 16-byte public
key fields. `SPECSTR` supplies the Pure signing prefix. The witness
stream consists of the 7,856-byte signature, in standard order.
Each [`CHAIN`](register-script-introspection.md#chain-inputs) reads its
starting value from that stream and its digit from a register. The
complete verifier dispatches 392 instructions.

| Register verifier | Witness in the signed example | Witness that funds every valid round count |
| --- | ---: | ---: |
| Current draft, scalar `REPEAT` and `CHAIN` | 8,052 B, no annex | 8,052 B |
| Earlier experiment, batched `CHAINS` | 8,253 B, no annex | 13,061 B |

The **8,052-byte witness covers every valid signature without an annex**.
It reserves 8,216 CU, or 32,864 ticks. The signed example uses 8,007
ticks and the conservative all-signature bound is 12,278. Each round
pays for its padded full preimage, including already prepared blocks.
Repeated visits to prefix segments are grouped once per chain.
[Scalar BIP vectors](slh-dsa-sha2-128s-script.md#test-vector-and-reference-implementation) ·
[Batched and scalar comparison](studies/chain-vectorization.md#scalar-register-loops-writing-to-the-main-stack)

## Measured sizes

The main leaf, provisionally `0xda`, has fifteen registers. Its program
can reserve up to 520,000 bytes for memory regions. Up to 255
[program-wide cursors](register-script.md#program-wide-cursors)
use separate storage and start at age zero for free.
`EMPTY` starts a region with no live cells. `FILL` initializes all
cells at entry. `BREAD` and `BWRITE` select an entry by how many
newer entries are ahead of it. Routines share the same memory.
[Wire format](register-script.md#program-directory) ·
[Native memory bounds](interpreter/README.md#memory-bound)

The Recursive Stwo example verifies a 224,896-byte proof and hints.
The batched replay uses a **5,845-byte** compact Zstd item. Plain
calls use a **17,661-byte** item including 21 bytes of page choices.
Both sizes include the selector and decoded length. The respective
witnesses occupy 230,752 and 242,568 bytes.
[Transport measurements](p2mr-program-compression.md#compression-measurements) ·
[Memory measurements](studies/declared-deque-results.md) · [Historical comparison](studies/stark/routines/release.md)

All sizes are bytes. The first witness column uses the raw program. The
second uses the relay-selected program item for the same signed spend.
Both include the stream, depth-one control block and witness framing.
All the spends below are annex-free. Run `python3 demo/deque_signatures.py --transport`
for the application corpus. The standard FIPS and 26-chain Winternitz
examples have separate signed vectors. Transaction base bytes
are additional. Signing limits apply across
all outputs using the same key.

| Verifier | Decoded program | Signature | Raw witness | Selected witness | Established spend signatures per key | Signing queries in coverage model† |
| --- | ---: | ---: | ---: | ---: | --- | ---: |
| Standard SLH-DSA-SHA2-128s | 157 | 7,856 | 8,052 | 8,052 | Up to 2^64 | — |
| [SHRINCS, BXMSS-8](shrincs-signatures.md) | 181 | 659 | 879 | 879 | 256 leaf indices per key§ | — |
| [SHRINCS, stateless fallback](shrincs-signatures.md) | 183 | 5,776 | 5,998 | 5,998 | 2⁴⁰ in draft analysis§ | — |
| Compact Winternitz code trees, radix 128 | 192 | 2,424 | 2,655 | **2,650** | Proof open | 2⁴⁰ |
| Compact Winternitz code trees, radix 64 | 192 | 2,520 | 2,751 | 2,746 | Proof open | 2⁴⁰ |
| [Layered ring (RING)](layered-ring-signatures.md) | 532 | 2,526 | 3,099 | 3,091 | Proof open | Unestablished‡ |
| Grouped Winternitz code trees | 211 | 3,468 | 3,718 | 3,710 | Proof open | 2⁴³ |
| Five-layer radix-32 code trees for cold signing | 211 | 3,962 | 4,212 | 4,200 | Proof open | 2⁴³ |
| Winternitz code trees (WCT5) | 203 | 3,068 | 3,326 | 3,318 | Proof open | 2⁴⁰ |
| Yukon-inspired FORS and fixed-sum hypertree | 151 | 4,320 | 4,526 | 4,526 | Proof open | 2³⁵ |
| Yukon-inspired guarded graph and fixed-sum hypertree | 293 | 3,120 | 3,470 | 3,460 | Proof open | 2³⁸ |
| Certified directory | 217 | 7,440 | 7,824 | 7,824 | Up to 2^64 − 65,536 | — |
| One-time Winternitz draft, 26 radix-32 chains | 86 | 432 | 573 | 573 | **1** | — |
| One-time Winternitz study, 22 radix-64 chains | 86 | 368 | 509 | 509 | **1** | — |

† Each signature can reveal some values from a forest. The model asks
whether an observer who sees many genuine signatures already has every
value needed for one new, uniformly random challenge. At the listed
number of signatures, that probability averages at most 2⁻¹²⁸ across
signing histories. The column gives the largest power of two supported
by each profile’s bound. A safe signing lifetime against an adversary
requires a proof for the full scheme.
[Assumptions and calculations](signature-lifetime-analysis.md)

‡ The RING paper estimates bottom-opening coverage at 2⁴⁰ honest signatures
under an approximate model. A bound meeting the criterion above remains open
for RING. [RING security considerations](layered-ring-signatures.md#security-considerations)

§ SHRINCS signature sizes here omit the one-byte indicator fixed
by the selected leaf. Both programs embed the eight-byte `bitcoin0`
context. BXMSS-8 permits one signature per leaf index.
The upstream draft security analysis models up to 2⁴⁰ stateless
signatures per public key.
Its reductions and bounds are published but await sufficient independent
review; full-scheme machine checking is in progress.
[SHRINCS security considerations](shrincs-signatures.md#security-considerations) ·
[Draft analysis](https://github.com/SHRINCS/Security-Analysis)

FIPS 205 gives its forgery-resistance claim for up to 2^64 signed messages.
The certified-directory reduction reserves 65,536 signing calls from that
budget for enrollment. Both figures assume the key is dedicated to the
listed use. The signer retires a one-time Winternitz key before signing, even if the
transaction never confirms. Rebroadcasting the saved signature consumes
no further signing use. [FIPS 205 §11](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=53) ·
[Directory security argument](compact-slh-signatures.md#security-considerations) ·
[One-time key retirement](one-time-wots.md#key-retirement)

The radix-128 compact profile uses 19 upper chain states per layer,
saving 96 bytes per self-transfer over radix 64. The signed transaction
occupies **2,746 bytes (757 vB)** with compact Zstd. Building an upper tree costs
5,060,427,776 chain steps, up from 2,906,652,672. Both use the same
42-bit forest geometry and have open concrete forgery bounds.
[Compact WCT profiles](yukon-register-signatures.md#how-the-scalar-chain-price-changes-the-choice) ·
[Signed radix-128 transaction](demo/vectors/deque/wct.json)

Keeping the older WCT5 and FORS geometries also gives a faster-signing
option at their existing witness sizes. Changing only the upper digit
sum cuts the expected counter search per layer from 10.4 million to
119 trials for WCT5 and from 3.92 million to 219 for FORS. These
parameter projections exclude tree construction. The current guarded-graph spend also funds the original 1,064 sum
without an annex. [Parameter calculations](yukon-register-signatures.md#how-the-scalar-chain-price-changes-the-choice)

### Key generation and signing under Yukon’s rules

The historical signing-cost study used flat-leaf transactions. Yukon
requires separate distributional bounds for key generation
(395,263 oracle blocks) and signing (3,744,996). The WCT figures
below count padded SHA-256 compressions. The upstream figures count
64-byte oracle request blocks in its three RV64 images. Each signing
measurement starts with only the secret and message.

| Construction | Signature | Complete P2MR transaction | Keygen | Sign on the recorded digest | Yukon status |
| --- | ---: | ---: | ---: | ---: | --- |
| Earlier five-layer radix-16 WCT | 4,532 B | 4,891 B | 326,153 | 2,292,584 | Uncertified |
| Five-layer radix-32 WCT | 3,962 B | 4,342 B | 235,017 | 3,208,761 | Uncertified |
| Grouped WCT | 3,468 B | 3,848 B | 326,153 | 71,368,865 | Exceeds signing budget |
| RING, two-layer reference signer | 2,526 B | 3,253 B | ≥31,457,280 | ≥94,371,840 | Exceeds both budgets |
| Upstream SHRINCSPL-US | 2,844 B | No Register Script spend | 355,071 | 3,537,252 | Accepted upstream |

The two RING lower bounds count only upper-tree chain rounds, each of
which uses one SHA-256 compression. Cold signing rebuilds both trees.
[RING tree construction costs](studies/layered-ring.md#two-winternitz-layers)

The five-layer radix-32 profile saves 549 transaction bytes relative
to the earlier five-layer profile. Its modeled signing cost averages
3.28 million padded compressions and passes the numerical signing
moment threshold assuming independent uniform challenges. The
3,891-byte transaction target is 451 bytes smaller. The three-layer
profile reaches that size with much more expensive cold signing.
[Cold signing assumptions and calculation](fast-wct-signatures.md#cold-signing-with-five-radix-32-layers) ·
[Size and work derivation](fast-wct-signatures.md#can-this-family-save-1000-bytes-under-both-yukon-budgets) ·
[Grouped WCT spend](demo/vectors/wct_fast_spend.json) ·
[Replay the certified upstream entry](demo/README.md#replaying-the-certified-yukon-entry)

### Other signature profiles

The certified directory saves 416 signature bytes and 228 complete
witness bytes per spend in exchange for 360 KiB of reusable public
enrollment data. The standard-signature
reduction and the directory draft state their distinct assumptions.
[Standard-signature reduction](fips205-reduction.md) ·
[Directory security argument](compact-slh-signatures.md#security-considerations)

The 26-chain one-time signer averages **10,408 randomizer trials** per
signature, down from 59,133 for the previous 676-byte witness. Every
valid signature has 263 verification rounds. A 22-chain study takes
the witness down to **509 bytes** at about 789 million expected trials.
The fixed-sum codebook is smaller at that setting. Both constructions
require one-time key retirement and have open concrete quantum and
multi-key security bounds. [One-time draft](one-time-wots.md) ·
[Signed parameter comparisons](compact-wots-study.md)

## Reproduce the results

The C11 interpreter runs the published Register Script leaf with a reusable
workspace. Its differential suite replays the signed examples against the
Python reference. [Build and run the C interpreter](interpreter/README.md)

From this proposal directory, run the published standard-signature
vector and the regression suite. Transport tests require Python 3.14
with `compression.zstd` and a C11 compiler.

```sh
python3 demo/register_stream.py
python3 -m unittest discover -s demo
```

The vector replay checks the program against the assembler, reconstructs
the input digest, verifies the Pure signature with a separate implementation,
executes the leaf and checks the serialized witness hash. The recorded
unpadded input executes **392 instructions and spends 8,007 ticks**
including entry. Replay is offline.
The guide lists the companion vectors and the OpenSSL prerequisite for
optional fresh-signature tests. [Replay guide and vector provenance](demo/README.md)

## Review material

- The 157-byte FIPS verifier uses unsigned field operations. Its program and every other hash-based verifier profiled in the suite omit `MUL`. The arithmetic study measures the benefit of wider numeric operands and multiplication separately on a Finney field limb. [Arithmetic measurements and encoding choices](studies/arithmetic/README.md)
- Arithmetic, predicates and framed lengths use eight-byte little-endian words. Transaction amounts feed arithmetic directly. `LOAD32` zero-extends four little-endian witness bytes. [Word encodings](register-script.md#constants-and-witness-reads)
- RegScript retains `CHAIN` and `PATH` for verification speed. On an Apple M4, the historical 199-byte SLH-DSA verifier took 82 µs on the benchmark signature. The compact shared routine using a SHA-256 midstate took 264 µs. [Same-signature benchmark and fresh P2MR spend](studies/hash-routines.md)
- `XOR`, `AND`, `OR`, `INVERT` and `BYTEREV` operate on byte strings up to 520 bytes. [Encoding and unequal-length behavior](register-script.md#byte-strings-and-bitwise-operations)
- [Great Script Restoration and Register Script](studies/gsr.md) compares the same SHRINCS signatures in both languages. The historical two-leaf Register Script spends weigh 1,301 WU for BXMSS-8 and 6,425 WU for stateless fallback, versus 1,447 and 6,742 WU on the GSR prototype.
- [GreatRSI and Register Script](studies/greatrsi.md) compares the two 67-chain Winternitz verifiers, measures what changes in the 573-byte spending path, and identifies what an exact port of GreatRSI would require.
- A 96-byte Schnorr signature on Finney-384 verifies using six-word field multiplication and two tagged SHA-256 hashes. The self-transfer weighs 130,788 WU with no funding annex. An earlier trial with two modular integer instructions weighs 30,358 WU with signed lookup windows or 299,211 WU with only the 96-byte signature as an argument. [Signed spend](studies/finney384.md) · [Carry and instruction experiments](studies/finney-carries.md) · [Wide modular arithmetic trials](studies/finney-modular/README.md)
- A historical experiment verified a 132-byte P-521 Schnorr signature with the earlier 64-bit instruction semantics. Its Mersenne field removes three quotient witnesses per point addition. The signed self-transfer weighs 649,226 WU, or 71,087 WU with the experimental wide operations and signed 18-bit windows. [Matched P-521 and Finney spends](studies/p521.md)
- The default P-521 signature check uses a 78-byte program and spends 3,047 ticks. The program reserves 762 CU, and the signed witness takes 247 bytes. Loading the same curve through explicit parameters costs 80,268 ticks. [Curve BIP and signed spends](register-curves.md#reference-implementation-and-test-vectors)
- Signed FIPS spends use `TIMELOCK ABS_HEIGHT` (159 program bytes) or `ABS_TIME` (165 bytes). The WOTS-or-Schnorr policy uses `REL_BLOCKS` or `REL_TIME512` on its recovery branch (174 bytes in either case). [Signed policy examples](register-script.md#signed-spending-policy-examples)
- [Layered-ring design comparisons](studies/layered-ring.md) show how a historical 590-byte verifier reduced the two-layer witness by 102 bytes and what smaller trees save the signer.
- [Validation cost analysis](validation-dos-audit.md) derives block-wide work bounds, identifies measured Python workloads and lists the native benchmarks still required to calibrate the tariff.
- [Explored designs and primitives](studies/README.md) compares byte-escape compression, macros, stack opcodes and alternative register layouts, with their signed fixtures.

The suite's original material is available under the BSD 3-Clause license.
The demo guide identifies the upstream verification code and conformance
data and their notices. [License](LICENSE) · [Attribution](demo/README.md#tests-and-interoperability)
