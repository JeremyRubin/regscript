# Great Script Restoration and Register Script

On the same SHRINCS draft, the RegScript prototype at `903c5d29` saves
**146 WU (10.1%)** on the stateful spend and **317 WU (4.7%)** on
fallback against Julian Moik’s Great Script Restoration (GSR) prototype.
The shorter P2MR control block accounts for 32 WU in each case. The rest
comes from the program and witness encoding. Each transaction has one
input and one output. [GSR measurements][results] ·
[SHRINCS P2MR specification and signed vectors](../shrincs-signatures.md) ·
[Historical GreatRSI comparison](greatrsi.md)

This historical comparison uses SHRINCS at `4cd63a6`, which uses four
zero bytes in the hash for selecting a stateful signature. The current
RegScript programs use eight zero bytes under SHRINCS draft 0.2.0 and
embed the `bitcoin0` context. The programs measured here use
`bitcoin-tx`. Changing the context requires fresh signatures on both
paths. [Current comparison](../posts/regscript-vs-gsr.md)

## What the SHRINCS transactions measure

All rows use the same SHRINCS draft, 48-byte public key, signature
format and `bitcoin-tx` context. The stateful key has 256 distinct
signing leaves (BXMSS-8). Both GSR and Register Script commit to the
stateful and stateless programs in one output. The transaction spends
one input back to an output with a 34-byte scriptPubKey. Whole-transaction
weight is therefore 378 WU plus the serialized input witness. The
native comparison below models a dedicated SHRINCS check with a
48-byte public key: one push byte, the key, and one opcode make a
50-byte leaf. This assumes that the check fixes the `bitcoin-tx`
context in its semantics. The register programs embed its 12-byte
encoding alongside the 48-byte key. The SHRINCS BIP specifies the key
and signature scheme, not this Bitcoin opcode. The 32-byte P2MR root
is committed in the 34-byte output scriptPubKey; it is not the revealed
leaf script.
[Submitted SHRINCS draft][submitted-scheme]

| SHRINCS spending path | Program B | Signature B | Witness B | Transaction WU | vB |
| --- | ---: | ---: | ---: | ---: | ---: |
| Stateful, modeled dedicated SHRINCS check | 50 | 660 | 749 | 1,127 | 282 |
| Stateful, GSR macros and `OP_TX` | 336 | 660 | 1,069 | 1,447 | 362 |
| Stateful, Register Script and `SIGHASH` | 224 | 660 | 923 | 1,301 | 326 |
| Stateless, modeled dedicated SHRINCS check | 50 | 5,777 | 5,866 | 6,244 | 1,561 |
| Stateless, GSR macros and `OP_TX` | 514 | 5,777 | 6,364 | 6,742 | 1,686 |
| Stateless, Register Script and `SIGHASH` | 231 | 5,777 | 6,047 | 6,425 | 1,607 |

Julian's December 6 post modeled a 51-byte native leaf, one byte
larger than the dedicated check modeled here. Its published comparison
uses 1,128 and 6,245 WU; the 50-byte model gives GSR differences of
320/1,127 = **28.4%** and 498/6,244 = **8.0%**. The dedicated-check
model assumes a 33-byte control block. The two-leaf GSR spend has a
65-byte P2TR control block. On the same two-leaf P2MR framing as ours,
GSR would occupy 1,415 and 6,710 WU,
respectively. That leaves **114 and 285 WU** attributable to program
encoding and witness framing in these implementations. The GSR prototype
ran on P2TR and assumes P2MR for protection against a quantum key-path
spend. Both native figures model serialization only. Compared with the
50-byte leaf, the register programs add 174 and 181 bytes, respectively.
[December 6 post][day6] ·
[Upstream transaction comparison][native]

We decoded the upstream transactions and checked both signatures against
the reconstructed `OP_TX` messages with the upstream SHRINCS reference
verifier. We also ran those signatures in Register Script with the
original messages supplied as data. For the table, the same upstream
signer produced fresh signatures over each register leaf's
`SIGHASH_DEFAULT`. Both paths spent the same P2MR root, and both rejected
the original signature when the payment changed. GSR hashes selected
transaction fields and the tapleaf through `OP_TX`. Register Script
computes the BIP 341 script-path digest. The two transaction commitments
produce different signed messages. [GSR fixtures][fixtures] ·
[Comparison replay](../demo/compare_gsr.py)

### Holding the signature and message bytes fixed

These upstream stages supply a 32-byte message as an argument. They
isolate verifier encoding and witness layout from transaction binding.
Each control block is 33 bytes in this table.

| Upstream fixture | Raw signature B | GSR program / witness B | Register program / witness B |
| --- | ---: | ---: | ---: |
| 1b, standalone WOTS+C | 514 | 250 / 836 | 125 / 710 |
| 3b, BXMSS-8 | 660 | 333 / 1,067 | 224 / 955 |
| 4a–4c, three stateless signatures | 5,777 | 511 / 6,362 | 231 / 6,079 |

GSR's stage 1 also gives a controlled measurement of its own macros.
Emitting the same verifier inline takes 8,922 program bytes and 9,510
witness bytes. Macros reduce those to 250 and 836. In our separate
FIPS experiment, the 326-byte stack verifier used a local literal
dictionary and proposed hash instructions. It measures another codec.
[Upstream stages][results] · [Local FIPS encoding study](compact-fips205.md#literal-macros-and-prior-byte-copies)

## Language and cost model

The linked **BIP 440** specifies a transaction-level varops budget.
**BIP 441** specifies restored opcodes in tapleaf `0xc2`. Julian's full
proposal also includes transaction introspection through `OP_TX`, extended
primitives and reusable macros. The application measurements use the
`bitcoin-gsr/bitcoin` fork at `1ef8163`. Each of these is a proposed
change to Bitcoin consensus. [BIP 440][440] · [BIP 441][441] ·
[Julian's five-draft overview][overview]

| Design question | Full GSR proposal | Published Register Script |
| --- | --- | --- |
| How is code reused? | Declare instruction bodies at the start of the script. Calls can appear at nonadjacent sites and inside later declarations. Calls name earlier definitions, so expansion is finite. | `REPEAT` executes an inline body 1–256 times and exposes the iteration index. Up to four loops can nest. `CALL` invokes a shared routine. The verifier has 15 named registers. |
| What does validation pay for? | Scan committed instructions, cap the unrolled script at 4 MB, charge for expansion including skipped branches, then charge executed operations. The full branch excludes specified pre-GSR inputs from funding and charges 500,000 varops per funding Taproot script-path commitment. | Scan the encoded program once and each loop body once for reserved success markers. Charge executed instructions, visited operands and hash work to the input’s own allowance. By default each input gets `4 × (164 + serialized witness bytes)` ticks. An absolute declaration can replace the default, with any excess charged to effective weight. |
| What can scripts manipulate? | Restored concatenation, bitwise operations, slicing, shifts and large unsigned arithmetic. Stack items may reach 4 MB with 8 MB across both stacks. | `XOR`, `AND`, `OR`, `INVERT` and byte reversal (`BYTEREV`) operate on values up to 520 bytes. Arithmetic uses 64-bit words with a two-word product. Vector `HASH` accepts up to 64 segments of 520 bytes. `SHA256STREAM` can also continue across calls. Addressed `CHAIN` and `PATH` cover recurring signature operations. |
| What can a program authorize? | `OP_TX` selects transaction fields for hashing or for checks on the spending transaction. | `SIGHASH` supplies the seven defined Taproot hash types. [`TXGET`](../register-script-introspection.md#indexed-transaction-fields) reads indexed transaction and spent-output fields. A separate P2MR delegation draft lets later inputs reuse an earlier input's scoped authorization. |

The official BIP 440 draft illustrates a pool of 10,000 varops per WU
of total transaction weight. The amended `gsr-full` text specifies the
exclusions above. A GSR varop and a register work unit have different
definitions. GSR's native benchmarks across 14 systems give its tariff
an empirical basis. The published Register Script tariff still needs
comparable native calibration. [Official BIP 440 benchmarks][440] ·
[Full-branch tariff][full440] · [Reusable macros][macros] ·
[Register rules](../register-script.md) · [Register validation analysis](../validation-dos-audit.md)

Byte reversal also helped the earlier Finney field code. It read a
four-byte big-endian limb by slicing four bytes separately, then
joining them in reverse order with a zero sign byte. In that encoding,
one four-byte `SLICE`, `BYTEREV` and a `JOIN` appending `00` produced the
same Script number in **12 program bytes and three instructions**, down
from 24 bytes and five instructions. The [current Finney compiler](finney-ring/README.md)
uses `BYTEREV` to convert limbs to little-endian arithmetic words.
[Finney limb decoder](../demo/finney_mul.py) ·
[Register byte operations](../register-script.md#byte-strings-and-bitwise-operations)

The cost difference is visible on SHRINCS itself. GSR expands its
336-byte stateful and 514-byte stateless leaves to 8,279 and 38,462
bytes. Expansion accounts for 2.66M of 10.75M measured varops on the
first spend and 12.69M of 55.79M on the second. The authors' model
funds about 2,070 stateless chain rounds in the recorded transaction.
It estimates that about one signature in 10³⁹ would require signing
again. GSR's macros also support cross-site reuse that a single inline
loop cannot express directly. The prototype reports median verification
times of 265 microseconds and 1,455 microseconds on an Apple M4 Pro.
There is no matched native timing for the register programs.
[December 5 macro post][day5] ·
[GSR expansion and round measurements][rounds]

The register stateful verifier always executes 240 hash rounds. It
pays 856 fixed units plus one per nonempty chain and one per set bit in
the one-byte leaf index, for at most **896 of 4,348** units. Its FXMSS
parent address places the type after the index, so the verifier spells
out eight generic hash steps inside a loop. The stateless verifier uses
`PATH` for FORS and XMSS and `CHAIN` for the five WOTS layers. It pays
2,842 fixed units plus at most 2,550 rounds and 175 nonempty chains.
For each layer, if the checksum is `C`, the 32 message digits and
three checksum digits take `C + 45 − sum(hex digits of C)` verifier
rounds. This is at most 510 over `0 ≤ C ≤ 480`.
That is **5,567 of 24,844** units. Both register witnesses fund every
valid signature of their respective profile without an annex.
[Register programs](../demo/shrincs_gsr.py) · [Register hash tariff](../register-script.md#work-accounting)

## What carries over to the rest of the suite

* **Standard FIPS 205.** The current 157-byte program verifies standard
  SLH-DSA-SHA2-128s, with a 7,856-byte signature and 8,052-byte witness.
  SHRINCS stateless fallback signs a different transcript with different
  tree parameters. The GSR experiment establishes that stack code with
  macros can implement the related SHRINCS construction. The
  [current comparison](../web/size-comparison.html) also measures the GSR
  version of the exact FIPS verifier. [FIPS verifier](../slh-dsa-sha2-128s-script.md) · [SHRINCS specification][scheme]
* **One-time, succinct and hybrid schemes.** Our 573-byte hot path retires
  the key after one signature. GSR's measured 1,069-byte SHRINCS hot path
  belongs to a 256-use stateful key with an authentication path. Our
  2,655-byte raw WCT witness, fast WCT variants and 3,099-byte raw RING
  witness make different signing-cost and security assumptions. Directory
  enrollment and scoped delegation change the key-management and
  multi-input costs independently of the choice of VM. [Suite sizes and lifetimes](../README.md#measured-sizes) ·
  [Delegation](../scoped-authorization-delegation.md)
* **Lattices and elliptic curves.** Julian's December 7 Falcon-512 post
  reports 15,170 WU for the round-3 SHAKE256 version and 4,060 WU with a
  modified SHA-256 HashToPoint that requires a matching signer. The
  pinned public repository records an earlier 16,289 / 4,566 WU pair.
  Its Keccak implementation uses the bitwise expression
  `a XOR (INVERT(b) AND c)` for each lane of the chi step. The
  current register byte operations express this part directly. Its
  polynomial product uses one multiplication of two 2,560-byte
  operands and would need a different implementation on the 64-bit
  VM. A complete register Falcon verifier remains unmeasured.
  Our Finney-384 and P-521 studies likewise found a large cost difference
  between software arithmetic and native operations. Register Script now
  specifies the curve register, registered-curve pricing and x-only
  Schnorr verification. [December 7 Falcon post][day7] ·
  [Public Falcon implementation][falcon] · [Keccak round in Script][keccak] ·
  [Register Script](../register-script.md) · [Curve studies](custom-curve/README.md)

## Reproduce the comparison

The [standalone SHRINCS replay](../demo/shrincs_spend.py) verifies
the historical flat-leaf witnesses offline. For the current `0xda`
spends, run `python3 demo/deque_signatures.py shrincs-stateful shrincs-stateless`.
To reproduce the historical external comparison, use Python 3.11 or later.
From this repository, supply a local clone
of the public fixture repository pinned below. The replay uses its
unmodified reference signer, verifier and recorded GSR transaction hex.
It prints local work and serialized sizes. GSR interpreter timings and
varops above are the upstream node's measurements.

```sh
git clone https://github.com/bitcoin-gsr/shrincs-gsr.git /tmp/shrincs-gsr
git -C /tmp/shrincs-gsr checkout 83ec6cc7f2028736796c44b8cb67019930792ebb
python3 demo/compare_gsr.py /tmp/shrincs-gsr
```

[440]: https://github.com/bitcoin/bips/blob/503939b53d032d8d623eb3367cb0aae68c481947/bip-0440.mediawiki
[441]: https://github.com/bitcoin/bips/blob/3a13d60ff202b94b9e02e7c58d6a7e87a94f3899/bip-0441.mediawiki
[full440]: https://github.com/jmoik/bips/blob/0254e6b5728a657575c1015b79682279bb608914/bip-0440.mediawiki#design
[macros]: https://github.com/jmoik/bips/blob/0254e6b5728a657575c1015b79682279bb608914/bip-unknown-reusable-macros.md#specification
[overview]: https://mirror.b10c.me/lists/bitcoindev/34b14b4f-7dce-466e-9d80-1af3b465c40fn@googlegroups.com/
[results]: https://github.com/bitcoin-gsr/shrincs-gsr/blob/83ec6cc7f2028736796c44b8cb67019930792ebb/gsr/results.md
[native]: https://github.com/bitcoin-gsr/shrincs-gsr/blob/83ec6cc7f2028736796c44b8cb67019930792ebb/README.md#full-transaction-size-compared
[rounds]: https://github.com/bitcoin-gsr/shrincs-gsr/blob/83ec6cc7f2028736796c44b8cb67019930792ebb/README.md#L267-L318
[fixtures]: https://github.com/bitcoin-gsr/shrincs-gsr/blob/83ec6cc7f2028736796c44b8cb67019930792ebb/gsr/fixtures.py
[scheme]: https://github.com/SHRINCS/shrincs-bip/blob/4cd63a6497a0ba7c5e99699b94d33973546d9e37/SHRINCS.md
[submitted-scheme]: https://github.com/bitcoin/bips/blob/7bfbd444c4dd8b3899413509b4c0fec5a5c3a1de/bip-XXXX.md
[day5]: https://x.com/_julian256_/status/2129251868723347703
[day6]: https://x.com/_julian256_/status/2129555863232819692
[day7]: https://x.com/_julian256_/status/2129986440666755549
[falcon]: https://github.com/bitcoin-gsr/falcon-gsr/blob/71dc1a8cc39a41613e4be586f8cf445b80deffdb/README.md
[keccak]: https://github.com/bitcoin-gsr/falcon-gsr/blob/71dc1a8cc39a41613e4be586f8cf445b80deffdb/keccak.py#L137-L145
