```
  BIP: ?
  Layer: Applications
  Title: Two-Path SHRINCS Signatures for P2MR
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: 360
```

## Abstract

One SHRINCS public key gives a wallet 256 stateful signing positions
and a stateless fallback. A fresh BXMSS-8 position produces a
**894-byte** raw witness. A wallet that has exhausted those positions or
lost its signing records can still spend with a **6,015-byte** witness.
The P2MR output commits to one RegScript verifier for each path. Both
sizes include the entire witness without an annex.
[SHRINCS specification][scheme] · [Register Script](register-script.md)

## Copyright

This specification, its Register Script implementation and its signed
spend vectors are licensed under BSD-3-Clause. The upstream SHRINCS
draft and reference signer are separately available under
`CC0-1.0 OR MIT`. [SHRINCS license][upstream-license]

## Motivation

A wallet might need several signatures under one public key, including
replacements for transactions that never confirm. Each stateful attempt
consumes one position. BXMSS-8 keeps the proof of that position at eight
sibling hashes, regardless of how many positions are left. A separate
TapLeaf for each verifier keeps the unused program out of the witness.

## Specification

### Keys and output

Use the key generation and signature algorithms of SHRINCS BIP draft
version 0.2.0, with the two-byte stateful structure `01 08` (balanced,
depth eight). Parse the 48-byte public key as `seed || sl_root || sf_root`,
three 16-byte strings in wire order. The nested trees authenticated by
these roots use SHRINCS addressing and child ordering. [SHRINCS algorithms][scheme]

Let `S` and `F` be the exact programs below and `v` be the Register
Script leaf version (provisionally `0xda`). In these formulas, `CS` is
Bitcoin CompactSize and `||` is byte concatenation. Sort the two leaf
hashes lexicographically as unsigned byte strings.

```text
leaf(program) = TaggedHash("TapLeaf", v || CS(len(program)) || program)
a, b          = sort(leaf(S), leaf(F))
root          = TaggedHash("TapBranch", a || b)
scriptPubKey  = 52 20 || root
```

The output tree consists of these two leaves. For a spend selecting one
leaf, the control block is the single byte `v | 1` followed by the
32-byte hash of the other leaf. [BIP 360](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki)

### Encoded programs

Each listing includes the one-byte directory `00`, which selects
the default memory region. Replace each bracketed name with its
16-byte public key component verbatim. Whitespace adds no bytes.
The programs embed all 48 public key bytes and the 12-byte encoded
context `000a || "bitcoin-tx"`. Each stores the context and the
opposite branch's root together in a single 28-byte literal.

**Stateful program S (196 bytes)**

```text
002110 <sf_root> 2f01162201f70f102f10 <seed>
6002402d030164030227032f1c000a626974636f696e2d7478 <sl_root>
df001fbf43420104811f5f8204050216af0004812805960cfb00a7060000c781
f0290110501f1137c600010810ef08070f6f0500040927302901111faf000409
299f2901122501f8500721bf1540081037330701b72907b8a600c733030007b2270530
1fef00022703092981c140
```

**Stateless program F (200 bytes)**

```text
0006102410 <seed> 2510 <sl_root> 2f1c000a626974636f696e2d7478 <sf_root>
df00119f0604058118970604012439388c243a28b7095004686e04042d300953
30001e6b030e130a50090f3c48000d4c300c0d047f0b0c8d6fff1daf0e140a28
899f1afb00a0400f01b029009f0013046c018150221130cc00010610ef06000f6f050e
100a23301daf0e110a28a26b030e12247d0b0a096f0d3a29370939390037cd05
```

### Signing and witness

Let `m` be the 32-byte result of Register Script `SIGHASH` for the
selected leaf, hash type `0x00` (`SIGHASH_DEFAULT`) and unset
code separator position `0xffffffff`. Both programs compute `m` in the VM.
Sign `m` with the SHRINCS context consisting of the ten ASCII bytes
`bitcoin-tx`. For the stateful path, SHRINCS binds `sl_root` into its
contextualized message. For the stateless path, SHRINCS signs
`sf_root || m` with its stateless component under the same context.
Fix any annex before signing, since its commitment enters `m`.
[SHRINCS signature algorithms][scheme] ·
[Transaction digest](register-script.md#transaction-signatures)

The selected leaf fixes the upstream signature's first byte. For
`S`, require a 660-byte signature starting with `f7` (height 247).
For `F`, require a 5,777-byte signature starting with `ff`. Omit
this indicator and supply all remaining bytes in order as one
Register Script witness item. Follow it with the selected program,
the control block and the optional annex. To verify with the upstream
API, prepend the corresponding indicator to the witness stream.

| Path | Stream fields in wire order | Bytes |
| --- | --- | ---: |
| Stateful | 16-byte randomizer, one-byte leaf index, two-byte big-endian grind counter, 32 16-byte WOTS+C chain values, eight 16-byte authentication nodes | 659 |
| Stateless | 16-byte randomizer, ten FORS openings of fourteen 16-byte values each, five hypertree layers of 35 16-byte WOTS values and nine 16-byte authentication nodes each | 5,776 |

Both streams have a three-byte CompactSize length. The programs
consume the entire stream. With the 33-byte control block, item
count and length fields, the full witness without an annex occupies
`39 + len(stream) + len(program)` bytes.
[Witness stream](register-script.md#specification)

### Signing state

A signer MUST allocate each stateful index from 0 through 255 at most
once across all outputs and all signers sharing the key. Before releasing a stateful
signature, the signer MUST durably reserve its position against reuse,
including concurrent signers and recovery from backups. A signed but
unconfirmed transaction consumes its position. If a signer cannot
establish a fresh position, it MUST use the stateless path or a
different key. A signer can choose the stateless path at any time.
[SHRINCS state management][state]

## Rationale

The leaf already commits to the path. The stateful program supplies
height 247 wherever it enters a hash. The stateless indicator only
selects the signing algorithm. Omitting this byte preserves the
upstream signing interface and saves a separate path check.

The stateful program duplicates each Merkle node, then replaces the
right copy for an even index or the left copy for an odd index.
The stateless program computes FORS in the first hypertree iteration
so both operations share the layer-zero address. Each program uses
the default memory layout for mixed-width values. At most 32 or 35
slots are live, respectively. The default layout reserves 520,000
bytes in the native arena. An explicit variable-width region with
a 32-byte maximum would cost three more program bytes and reserve
1,088 or 1,190 bytes. [Memory bound](interpreter/README.md#memory-bound)

Both programs bind the opposite root into the signed transcript.
The companion hybrid policy combines independently generated one-time
and standard FIPS 205 keys. [SHRINCS implementation comparison](studies/gsr.md) ·
[Two-branch hybrid policy](p2mr-hybrid-signatures.md)

## Security Considerations

Either branch alone authorizes the output. Reusing a stateful position
on distinct messages exposes additional WOTS+C chain values and can
permit forgery, including after a wallet rollback. A compromised stateful
position can still authorize spends after stateless recovery. Parties accepting
a receiving policy should verify both templates and all 48 public key
bytes.

The pinned SHRINCS draft targets NIST security category 1. It selects
the stateless parameters assuming up to 2⁴⁰ signatures per public key.
The security analysis and its Lean formalization are drafts. The analysis
still needs independent review and audit. The published libshrincs proof
covers the WOTS+C component under a specified known-message experiment.

SHRINCS uses custom SLH-DSA parameters. A separate verifier here supports
the standard SLH-DSA-SHA2-128s parameter set.
[SHRINCS security target and parameters][scheme] ·
[Draft security analysis](https://github.com/SHRINCS/Security-Analysis) ·
[Lean draft](https://github.com/SHRINCS/Security-Analysis/pull/1) ·
[WOTS+C formalization](https://github.com/SHRINCS/libshrincs) ·
[Standard FIPS 205 verifier](slh-dsa-sha2-128s-script.md)

## Backward Compatibility

This application requires P2MR and the Register Script leaf version.
Wallets relying on these spending conditions must wait for both to be
enforced.

## Verification

The reference signer verifies each signature before the generator records
the signed leaf's work. The application tests reproduce both byte templates
and exercise leaf-proof and transaction binding for the same P2MR output.
The interpreter documentation states the scope of the Lean model. The
underlying SHRINCS security proof and the wallet's stateful position
management are separate obligations. [Interpreter verification](register-script.md#verification) ·
[Two-leaf tests](demo/test_shrincs_spend.py)

## Reference Implementation and Test Vectors

Both signed vectors spend the same 100,000-satoshi P2MR prevout and pay 90,000 satoshis back to its scriptPubKey, `52205bd05e54c8ea67e56e17435958469fd875bb392926a50e5c10d9450d9678ddc9`. The reproducible test key is specific to these vectors. The stateful path uses index 143. The generator verifies both alternatives with the upstream signer.
[Stateful vector](demo/vectors/deque/shrincs-stateful.json) · [Stateless vector](demo/vectors/deque/shrincs-stateless.json)

| Path | Program B | Stream B | Witness B | Transaction WU | Executed ticks | Default CU |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Stateful | 196 | 659 | 894 | 1,272 | 1,216 | 1,058 |
| Stateless | 200 | 5,776 | 6,015 | 6,393 | 5,968 | 6,179 |

Both signed spends use the raw program and omit the annex and
`BUDGET`. Each input has the default allowance of `164 + W` CU,
where `W` is its serialized witness size in bytes.
The [compact Zstd encoder](p2mr-program-compression.md) selects the
raw program for both spends.
One CU funds four ticks. The stateful path's 32 radix-16 digits sum to
240, leaving exactly 240 chain rounds. The stateless path uses at most
510 rounds across 35 chains per hypertree layer. The tick charge also
depends on how the rounds are distributed across those chains.
[Signed application replay](demo/deque_signatures.py) ·
[Register Script tariff](register-script.md#work-accounting)

Run `python3 demo/deque_signatures.py shrincs-stateful shrincs-stateless` to replay both alternatives. To regenerate them with the SHRINCS draft 0.2.0 reference signer, run:

```sh
python3 demo/deque_signatures.py --generate shrincs --shrincs-reference /path/to/bip-XXXX/impl/shrincs.py
```

The earlier flat-leaf spends and the pinned GSR comparison remain reproducible. [Flat-leaf replay](demo/shrincs_spend.py) · [GSR comparison](studies/gsr.md#reproduce-the-comparison)

### Choosing the transaction context

[Wayscript, footnote 22](https://github.com/BitcoinWaystone/bips/blob/411ae09456b249a0410ce0a06d2600cd4137f228/bip-wayscript.md#user-content-fn-22)
uses the eight ASCII bytes `bitcoin0`, ending in `0x30`. The
[SHRINCS context](https://github.com/SHRINCS/shrincs-bip/blob/main/SHRINCS.md#contexts)
identifies a signing use. Applications that want the same use can
agree on those bytes. A distinct context separates applications even
when a key and message coincide. The vectors here retain `bitcoin-tx`
for the comparison with SHRINCS-GSR.

For a context of `k` bytes and a 32-byte message, the inner SHA-256
input is `107 + k` bytes on the stateful path and `98 + k` on the
stateless path. Both start with the signature randomizer, the public
seed and the selected root. The stateful path also includes the
nine-byte leaf position. Both then append the encoded context, the
opposite root and the message. With nine bytes of minimum SHA-256
padding, a context of at most 12 bytes keeps both hashes within two
compression blocks.

| Context | Program bytes S / F | Inner hash bytes S / F | Blocks S / F |
| --- | ---: | ---: | ---: |
| `bitcoin0` | 194 / 198 | 115 / 106 | 2 / 2 |
| `bitcoin-tx` | 196 / 200 | 117 / 108 | 2 / 2 |
| Raw SHA-256 digest of `bitcoin-tx` | 218 / 222 | 139 / 130 | 3 / 3 |

The context follows signature-specific bytes, so its SHA-256
midstate cannot be reused. The common first block worth caching
is `seed || zero(48)` in the addressed hashes. It occurs 250 times
in the signed stateful example and 1,451 times in the stateless one.
A verifier can reuse the state after that block while charging for
all specified blocks. [Midstate measurements](studies/hash-midstate.md)

[`SHA256STREAM UPDATE`](register-script.md#op-hash) can save that
state for subsequent `SHA256STREAM FINALIZE` calls. `CHAIN` and `PATH`
take byte prefixes, so a verifier can cache the shared block internally
without changing their operands or the script.

### Size experiment with a context constant

A `SPECSTR` assignment for Wayscript could return the ten bytes
`0008 626974636f696e30`. A three-byte instruction plus an 18-byte
literal for the opposite root would save seven program bytes on
either path over the inline `bitcoin0` version. The resulting programs
would be 187 and 191 bytes. This would require a new assignment and
fresh signatures.

A one-byte `SPECSTR` ID for the 12 bytes `000a || "bitcoin-tx"`
would save **9 witness bytes** on either path. The existing 30-byte
`CONST` becomes a three-byte `SPECSTR` followed by an 18-byte
`CONST` for the other root. The first hash consumes three memory
entries together, so the extra operand costs no program bytes.

The [current table](register-script.md#constants-and-witness-reads)
has no such ID. For a size measurement only, we signed separate
transactions using ID 6 and its context `Bitcoin/P2MR/SLH-DSA-SHA2-128s`.
For the current templates this substitution gives 187- and 191-byte
programs and witnesses of 885 and 6,006 bytes. These signatures use a different signing domain.
Using this layout with `bitcoin-tx` requires a new assignment for
its exact encoded prefix and fresh signatures over the new leaves.

To reproduce the measurement, make these substitutions in the
templates before inserting a fresh test key. Retain the root bytes
following the first substitution and sign both paths with the
measurement context.

| Template | Original hex | Measurement hex |
| --- | --- | --- |
| Both | `2f1c000a626974636f696e2d7478` | `2fff062f10` |
| Stateful | `1fbf4342010481` | `1fbf4443010482` |
| Stateless | `119f06040581` | `119f06040582` |

## Acknowledgments

Conduition, Ethan Heilman, Mikhail Kudinov, Oleksandr Kurbatov,
Jonas Nick and remix7531 authored the SHRINCS scheme specification.
Julian Moik's SHRINCS-GSR implementation supplied the two-path
transaction comparison, the public test key and the choice of
`bitcoin-tx` context. [SHRINCS specification][scheme] ·
[SHRINCS-GSR fixtures][gsr-fixtures]

[scheme]: https://github.com/bitcoin/bips/blob/7bfbd444c4dd8b3899413509b4c0fec5a5c3a1de/bip-XXXX.md
[state]: https://github.com/bitcoin/bips/blob/7bfbd444c4dd8b3899413509b4c0fec5a5c3a1de/bip-XXXX/docs/state.md
[upstream-license]: https://github.com/bitcoin/bips/blob/7bfbd444c4dd8b3899413509b4c0fec5a5c3a1de/bip-XXXX.md#copyright
[gsr-fixtures]: https://github.com/bitcoin-gsr/shrincs-gsr/blob/83ec6cc7f2028736796c44b8cb67019930792ebb/gsr/fixtures.py
