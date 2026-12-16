# Register Script for Bitcoin

Register Script is a proposed way for a wallet to choose the program
that checks a Bitcoin spend. A node runs that program on the data the
spender supplies. The simplest example reads seven bytes, hashes them,
and checks the result against a digest. A wallet can also use a program
to verify a post-quantum signature over the transaction.

## Website and playground

- [Step through the hashlock](https://jeremyrubin.github.io/regscript/playground.html?example=hashlock)
  or [read the three instructions](web/editor/reference.md).
- [Browse the draft BIPs](#drafts) to see which proposals change node
  validation and which describe wallet or signer behavior.
- [Replay a signed spend locally](demo/README.md) or
  [embed the C verifier](interpreter/README.md#embedding-the-vm).
- [Check the Lean proofs](lean/README.md#coverage-of-the-current-release)
  or [build the site locally](web/README.md).

The implementation is available for testing. Deployment on Bitcoin
requires activation of P2MR and Register Script.
[Pay-to-Merkle-Root](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki)

## Lean proof system

For the current `0xda` leaf, the source-linked model of the C verifier
and the executable Lean specification agree on acceptance, ticks spent
and remaining, dispatches, hash calls and SHA compression blocks.
This holds for every witness under the documented resident-workspace
and host assumptions. The native 4HALF decoder also agrees
with the independent bit reader on rejection and on every output byte.
[Release theorems and assumptions](lean/README.md#coverage-of-the-current-release) ·
[Public verifier](lean/RegScript/CSourceReleaseVerifier.lean) ·
[Native decoder](lean/RegScript/FourHNativeDecode.lean)

The historical revision `e93dc658` includes a wallet proof that a
key-hash spend requires a matching public key and signature over the
transaction digest. [Signed template walkthrough](https://jeremyrubin.github.io/regscript/proving-safety.html#certificate) ·
[Historical verifier proof](posts/proving-the-regscript-verifier.md)

## Transaction introspection costs

Each cell shows **program bytes + other witness bytes = total bytes**.
The current column reports the authenticated deque examples. The template
digest projections use the historical flat encoding.

| Spend | RegScript today | Tapscript comparison | Flat template-digest projection |
| --- | ---: | --- | --- |
| Vault trigger | 533 + 246 = 779 | 41 + 170 = 211 with `OP_VAULT` | 451 + 246 = 697 for CTV, 479 + 246 = 725 for APOAS |
| Delayed withdrawal | 186 + 148 = 334 | 37 + 68 = 105 with CSV and CTV | **40 + 37 = 77** with CTV, or with APOAS before an input-count check |
| Vault recovery | 183 + 148 = 331 | 34 + 69 = 103 with `OP_VAULT_RECOVER` | 181 + 148 = 329, flat encoding |
| Counter with state in the output commitment | 484 + 116 = 600 | 20 + 38 = 58 for a single-leaf CCV counter | — |
| Counter with state in a second output | 215 + 149 = 364 | 446 + 239 = 685 for the published `OP_CAT` caboose | — |

The current trigger and withdrawal total 1,113 bytes. The earlier flat
comparison projected a reduction from 1,107 to 774 bytes with CTV. Its withdrawal saves 28 bytes over CSV and CTV in
Tapscript. The published Tapscript pair totals 316 bytes.
[Vault comparison and NOINPUT sketch](web/editor/introspection.md) ·
[Execution costs and sizing assumptions](web/editor/introspection-notes.md#script-size-and-cost) ·
[OP_VAULT test transactions](https://gist.github.com/jamesob/ad7e9b7096388eb0c8bfd34715bb87e9) ·
[BIP 443](https://bitcoin.org/bip/443/) ·
[OP_CAT signet counter](https://github.com/Bitcoin-Wildlife-Sanctuary/covenants-examples/blob/main/src/counter/SIGNET.md)

## Standard FIPS-205 spend

The current draft runs a scalar `CHAIN` for each Winternitz chain in
a counted loop. An earlier prototype ran all 35 chains in a layer
with one `CHAINS` instruction. The current 197-byte verifier includes
a four-byte directory for 35 slots of 16 bytes and carries its 7,984-byte
stream in one witness item. The earlier layout used 34 items.

| Register verifier | Witness in the signed example | Witness that funds every valid round count |
| --- | ---: | ---: |
| Current draft, scalar `REPEAT` and `CHAIN` | 8,220 B, no annex | 8,220 B |
| Earlier experiment, batched `CHAINS` | 8,253 B, no annex | 13,061 B |

The **8,220-byte witness covers every valid signature without an annex**.
It reserves 8,384 CU, or 33,536 ticks. The signed example uses 8,731
ticks and the conservative all-signature bound is 13,239. Each round
pays for its padded full preimage, including already prepared blocks.
Repeated visits to prefix segments are grouped once per chain.
[Scalar BIP vectors](slh-dsa-sha2-128s-script.md#test-vector-and-reference-implementation) ·
[Batched and scalar comparison](studies/chain-vectorization.md#scalar-register-loops-writing-to-the-main-stack)

## Drafts

Consensus drafts specify rules for validating nodes. Application drafts describe how
wallets and signers use those rules. [Read the draft summaries](https://jeremyrubin.github.io/regscript/guide/index.html).

### Program execution and encoding

| Draft | Layer | What it specifies |
| --- | --- | --- |
| [P2MR Register Script](register-script.md) | Consensus (soft fork) | Instruction encoding, witness reads, failure rules and the transaction compute pool used by the signature applications |
| [4HALF Compression for P2MR](p2mr-program-compression.md) | Consensus (soft fork) | Wire format, decoder rules and worked vectors for hash-committed program compression |
| [Wide REPEAT](register-script-widerepeat.md) | Consensus (soft fork) | Extends the maximum encoded loop body length while keeping the existing iteration bound. |

### Hashes and signature verification

| Draft | Layer | What it specifies |
| --- | --- | --- |
| [Register Script curve instructions](register-curves.md) | Consensus (soft fork) | `LOADCURVE` selects a named or explicit domain. `BIP340SCHNORR` checks an x-only signature over a 32-byte message. |
| [Legacy Cryptographic Hashes for RegScript](register-script-legacy-hashes.md) | Consensus (soft fork) | Optional leaf for verifying existing RIPEMD-160, SHA-1 and Bitcoin HASH160 commitments |
| [Standard SLH-DSA-SHA2-128s](slh-dsa-sha2-128s-script.md) | Applications | The exact 197-byte verifier, public-key substitution, Pure signing context and witness |
| [Certified subtree directory](compact-slh-signatures.md) | Applications | A stateless compact signature that uses a public directory enrolled before funding |
| [Compact one-time Winternitz](one-time-wots.md) | Applications | A 26-chain, fixed-sum signature template and the signer's key-retirement rules |
| [Succinct stateless signatures](yukon-register-signatures.md) | Applications | A 2,424-byte Winternitz code tree signature and signed comparison profiles |
| [Grouped Winternitz code trees](fast-wct-signatures.md) | Applications | Three- and five-layer profiles that trade signature bytes for cold signing work |
| [Layered-ring signatures (RING)](layered-ring-signatures.md) | Applications | A 44-layer ring and two Winternitz trees verified by a 598-byte RegScript program with a 561-byte tagged 4HALF presentation |

### Wallet spending and recovery

| Draft | Layer | What it specifies |
| --- | --- | --- |
| [Two-branch P2MR signatures](p2mr-hybrid-signatures.md) | Applications | A wallet policy with one fresh Winternitz key and a reusable standard SLH-DSA recovery key |
| [Two-branch SHRINCS signatures](shrincs-signatures.md) | Applications | Stateful BXMSS-8 spending and a stateless fallback under one P2MR root |

### Sharing authorization

| Draft | Layer | What it specifies |
| --- | --- | --- |
| [Scoped authorization delegation](scoped-authorization-delegation.md) | Consensus (soft fork) | An independent leaf through which an earlier input can authorize later inputs that select a matching subtree |

Register Script and delegation use BIP 360’s depth-zero execution rule. A single-leaf
output authenticates its TapLeaf hash directly and applies that leaf's
spending rules. The application size table below uses depth-one
control paths. The Stwo comparison uses depth zero. The signed delegation example uses a depth-zero source. [BIP 360 depth-zero change](https://github.com/bitcoin/bips/pull/2388) ·
[Delegation vector](scoped-authorization-delegation.md#test-vectors)

The separate BIP 360 compression proposal lets relayers use raw bytes
or a tagged 4HALF stream for the same decoded TapLeaf. P2MR tries the raw
commitment first. Register Script executes the authenticated program
and uses the physical witness size for its default compute contribution.
[P2MR program compression draft](p2mr-program-compression.md)

The separate [Wide REPEAT draft](register-script-widerepeat.md) adds a
three-byte body length for loops that need more than 255 body bytes.

## Measured sizes

The main leaf, provisionally `0xda`, has fifteen registers and up to
520,000 bytes of declared storage. A `BANK` starts empty and can act as a
stack, FIFO or circular history. An `ARRAY` starts full of zero values.
`BREAD` and `BWRITE` access any live entry by age. Routines share the
declared banks, and batched calls can encode the change in age between
two reads. [Wire format](register-script.md#declared-deques-and-shared-code) ·
[Native memory bounds](interpreter/README.md#memory-bound)

A **197-byte program** verifies a standard SLH-DSA signature on the
transaction digest. **4HALF Compression** is this proposal’s name for
Julian Moik’s **4H** format, in honor of Hal Finney. On the original
224,896-byte proof and hints, 4HALF encodes the bounded Recursive Stwo
verifier in **5,866 bytes**, or **5,867 bytes including the P2MR selector**.
On the same fixture, GSR with function macros uses 15,322 bytes under
4HALF and inline GSR uses 16,540. The older result-tape RegScript
encoding used 6,054 bytes. [SLH-DSA verifier](slh-dsa-sha2-128s-script.md#script) ·
[Declared-bank measurements](studies/declared-deque-results.md) · [Historical comparison](studies/stark/routines/release.md)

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
| Standard SLH-DSA-SHA2-128s | 197 | 7,856 | 8,220 | 8,220 | Up to 2^64 | — |
| [SHRINCS, BXMSS-8](shrincs-signatures.md) | 238 | 660 | 937 | 937 | 256 leaf indices per key§ | — |
| [SHRINCS, stateless fallback](shrincs-signatures.md) | 235 | 5,777 | 6,051 | 6,051 | 2⁴⁰ in draft analysis§ | — |
| Compact Winternitz code trees, radix 128 | 223 | 2,424 | **2,686** | **2,686** | Proof open | 2⁴⁰ |
| Compact Winternitz code trees, radix 64 | 223 | 2,520 | 2,782 | 2,782 | Proof open | 2⁴⁰ |
| [Layered ring (RING)](layered-ring-signatures.md) | 598 | 2,526 | 3,165 | 3,128 | Proof open | Unestablished‡ |
| Grouped Winternitz code trees | 249 | 3,468 | 3,756 | 3,739 | Proof open | 2⁴³ |
| Five-layer radix-32 code trees for cold signing | 249 | 3,962 | 4,250 | 4,230 | Proof open | 2⁴³ |
| Winternitz code trees (WCT5) | 232 | 3,068 | 3,355 | 3,353 | Proof open | 2⁴⁰ |
| Yukon-inspired FORS and fixed-sum hypertree | 174 | 4,320 | 4,549 | 4,549 | Proof open | 2³⁵ |
| Yukon-inspired guarded graph and fixed-sum hypertree | 338 | 3,120 | 3,515 | 3,487 | Proof open | 2³⁸ |
| Certified directory | 243 | 7,440 | 7,850 | 7,850 | Up to 2^64 − 65,536 | — |
| One-time Winternitz draft, 26 radix-32 chains | 97 | 432 | 584 | 584 | **1** | — |
| One-time Winternitz study, 22 radix-64 chains | 97 | 368 | 520 | 520 | **1** | — |

† The model allows many visits to the same forest position. After the
listed number of honest signing queries, the probability that prior
disclosures cover the bottom opening required by **one fresh uniform
challenge** is at most 2⁻¹²⁸, averaged over signing histories. The column
gives the largest power of two meeting that benchmark under the bounds
derived for each profile. Establishing a safe signing lifetime against
an adversary requires a full-scheme proof. [Assumptions, calculations and reproducible results](signature-lifetime-analysis.md)

‡ The RING paper estimates bottom-opening coverage at 2⁴⁰ honest signatures
under an approximate model. A bound meeting the criterion above remains open
for RING. [RING security considerations](layered-ring-signatures.md#security-considerations)

§ BXMSS-8 permits one signature per leaf index. The upstream draft
security analysis models up to 2⁴⁰ stateless signatures per public key.
Its reductions and bounds are published but await sufficient independent
review; full-scheme machine checking is in progress.
[SHRINCS security considerations](shrincs-signatures.md#security-considerations) ·
[Draft analysis](https://github.com/SHRINCS/Security-Analysis)

FIPS 205 gives its forgery-resistance claim for up to 2^64 signed messages.
The certified-directory reduction reserves 65,536 signing calls from that
budget for enrollment. Both figures assume the key is dedicated to the
listed use. A one-time Winternitz key is retired at signing, even if the
transaction never confirms. Rebroadcasting the saved signature consumes
no further signing use. [FIPS 205 §11](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=53) ·
[Directory security argument](compact-slh-signatures.md#security-considerations) ·
[One-time key retirement](one-time-wots.md#key-retirement)

The radix-128 compact profile uses 19 upper chain states per layer,
saving 96 bytes per self-transfer over radix 64. The signed transaction
occupies **2,782 bytes (766 vB)**. Building an upper tree costs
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

The certified directory saves 416 signature bytes and 370 complete
witness bytes per spend in exchange for 360 KiB of reusable public
enrollment data. The standard-signature
reduction and the directory draft state their distinct assumptions.
[Standard-signature reduction](fips205-reduction.md) ·
[Directory security argument](compact-slh-signatures.md#security-considerations)

The 26-chain one-time signer averages **10,408 randomizer trials** per
signature, down from 59,133 for the previous 676-byte witness. Every
valid signature has 263 verification rounds. A 22-chain study takes
the witness down to **520 bytes** at about 789 million expected trials.
The fixed-sum codebook is smaller at that setting. Both constructions
require one-time key retirement and have open concrete quantum and
multi-key security bounds. [One-time draft](one-time-wots.md) ·
[Signed parameter comparisons](compact-wots-study.md)

## Reproduce the results

The C11 interpreter runs the published Register Script leaf with a reusable
workspace. Its differential suite replays the signed examples against the
Python reference. [Build and run the C interpreter](interpreter/README.md)

From this proposal directory, run the published standard-signature
vector and the regression suite.

```sh
python3 demo/register_stream.py
python3 -m unittest discover -s demo
```

The vector replay checks the program against the assembler, reconstructs
the input digest, verifies the Pure signature with a separate implementation,
executes the leaf and checks the serialized witness hash. The recorded
unpadded input spends **8,731 ticks including entry and 871 dispatched instructions**. Replay is offline.
The guide lists the companion vectors and the OpenSSL prerequisite for
optional fresh-signature tests. [Replay guide and vector provenance](demo/README.md)

## Review material

- The 197-byte FIPS verifier uses unsigned field operations. Its program and every other hash-based verifier profiled in the suite omit `MUL`. The arithmetic study measures the benefit of wider numeric operands and multiplication separately on a Finney field limb. [Arithmetic measurements and encoding choices](studies/arithmetic/README.md)
- The 64-bit word ISA uses eight-byte big-endian registers for arithmetic, fixed four-byte little-endian witness loads, and explicit compact encoding at application boundaries. [Word encodings](register-script.md#constants-and-witness-reads)
- RegScript retains `CHAIN` and `PATH` for verification speed. On an Apple M4, the historical 199-byte SLH-DSA verifier took 82 µs on the benchmark signature. The compact shared routine using a SHA-256 midstate took 264 µs. [Same-signature benchmark and fresh P2MR spend](studies/hash-routines.md)
- `XOR`, `AND`, `OR`, `INVERT` and `BYTEREV` operate on byte strings up to 520 bytes. [Encoding and unequal-length behavior](register-script.md#byte-strings-and-bitwise-operations)
- [Great Script Restoration and Register Script](studies/gsr.md) compares the same SHRINCS signatures in both languages. The historical two-leaf Register Script spends weigh 1,301 WU for BXMSS-8 and 6,425 WU for stateless fallback, versus 1,447 and 6,742 WU on the GSR prototype.
- [GreatRSI and Register Script](studies/greatrsi.md) compares the two 67-chain Winternitz verifiers, measures what changes in the 580-byte spending path, and identifies what an exact port of GreatRSI would require.
- A 96-byte Schnorr signature on Finney-384 verifies using six-word field multiplication and two tagged SHA-256 hashes. The self-transfer weighs 130,788 WU with no funding annex. An earlier trial with two modular integer instructions weighs 30,358 WU with signed lookup windows or 299,211 WU with only the 96-byte signature as an argument. [Signed spend](studies/finney384.md) · [Carry and instruction experiments](studies/finney-carries.md) · [Wide modular arithmetic trials](studies/finney-modular/README.md)
- A historical experiment verified a 132-byte P-521 Schnorr signature with the earlier 64-bit instruction semantics. Its Mersenne field removes three quotient witnesses per point addition. The signed self-transfer weighs 649,226 WU, or 71,087 WU with the experimental wide operations and signed 18-bit windows. [Matched P-521 and Finney spends](studies/p521.md)
- The default P-521 signature check uses an 85-byte program and spends 3,050 ticks. The program reserves 763 CU, and the signed witness takes 254 bytes. Loading the same curve through explicit parameters costs 80,271 ticks. [Curve BIP and signed spends](register-curves.md#reference-implementation-and-test-vectors)
- Signed FIPS spends use `TIMELOCK ABS_HEIGHT` (200 program bytes) or `ABS_TIME` (207 bytes). The WOTS-or-Schnorr policy uses `REL_BLOCKS` or `REL_TIME512` on its recovery branch (193 bytes in either case). [Signed policy examples](register-script.md#signed-spending-policy-examples)
- [Layered-ring design comparisons](studies/layered-ring.md) show how the 590-byte verifier reduces the two-layer witness by 102 bytes and what smaller trees save the signer.
- [Validation cost analysis](validation-dos-audit.md) derives block-wide work bounds, identifies measured Python workloads and lists the native benchmarks still required to calibrate the tariff.
- [Explored designs and primitives](studies/README.md) compares byte-escape compression, macros, stack opcodes and alternative register layouts, with their signed fixtures.

The suite's original material is available under the BSD 3-Clause license.
The demo guide identifies the upstream verification code and conformance
data and their notices. [License](LICENSE) · [Attribution](demo/README.md#tests-and-interoperability)
