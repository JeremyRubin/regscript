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
**937-byte** raw witness. A wallet that has exhausted those positions or
lost its signing records can still spend with a **6,051-byte** witness.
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

Prepend `01 10 20 00` to the stateful instruction body and `01 10 23 00` to the stateless body. These directories reserve respectively 32 and 35 fixed 16-byte endpoints in memory region 0. Concatenate the hexadecimal octets below, replacing each bracketed name
with its 16-byte public key component verbatim. Whitespace adds no bytes.
The programs embed all 48 public key bytes plus the 12-byte encoded
context `000a || "bitcoin-tx"`. In the stateful program, the third
constant combines that context with `sl_root` into a 28-byte payload.
Its three `CONST` payloads therefore total 60 bytes, or 69 bytes with
their instruction headers.

**Stateful program S (234-byte body, 238 bytes with directory)**

```text
b00010 <seed> b20010 <sf_root> b3001c000a626974636f696e2d7478 <sl_root>
6105002f2f2f23d4000501c5ff01f70610070168030527071d20060600020803
041d200406000d08680201080a02bc0001161d1005080c0d280a9d0d000420ae
0d0001ceff01f0bc0001106903080c27501f0f3ecd0001010b10ef0b0e0f6f02
0930bc0001111b1004080c2c9fbc000112ba00011f50072b06103e07070101be
030eb0140e04046602060b66020b063707000701450a3003011b100701052707
0c2c06cb02
```

**Stateless program F (231-byte body, 235 bytes with directory)**

```text
b3003c <seed> <sl_root> 000a626974636f696e2d7478 <sf_root>
348300101035831010106205042f2f2f23d7000001c0ff01ff06101120030603
071818040604012439088c24083a08b709046b05021009130a5009103c48000d
024c300c0d047f0b0c8d6fff1d1007021009140a288950044d6b06023009100a
239c0d000420a00c0f0290000404036c020c0050220f30cc0001010610ef0600
0f6f020b301d1007023009110a28a26b0502300912247d0b0a096f0d3a093709
043909003708cd05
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

Supply the upstream signature bytes in order as a single Register Script
witness item, followed by the selected program, the control block and
the optional annex. Apply ordinary P2MR commitment and Register
Script execution rules. The programs consume the entire stream.

| Path | Signature fields in wire order | Bytes |
| --- | --- | ---: |
| Stateful | `f7`, 16-byte randomizer, one-byte leaf index, two-byte big-endian grind counter, 32 16-byte WOTS+C chain values, eight 16-byte authentication nodes | 660 |
| Stateless | `ff`, 16-byte randomizer, ten FORS openings of fourteen 16-byte values each, five hypertree layers of 35 16-byte WOTS values and nine 16-byte authentication nodes each | 5,777 |

Both signatures have a three-byte CompactSize item length. The program supplies the message and public key internally.
The control block selects the spending path. [Witness stream](register-script.md#specification)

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

The two programs preserve the upstream key format, signature bytes and
context. A wallet can use a SHRINCS signer directly once it computes the
selected leaf's digest. The two programs share public key material and
bind the opposite root into the signed transcript. The companion hybrid
policy instead combines independently generated one-time and standard
FIPS 205 keys. [SHRINCS implementation comparison](studies/gsr.md) ·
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

Both signed vectors spend the same 100,000-satoshi P2MR prevout and pay 90,000 satoshis back to its scriptPubKey, `5220457f05636d5826b5f8540377f627b903fbd05cd3ae426d259603de9599cef39a`. The reproducible test key is specific to these vectors. The stateful path uses index 143. The generator verifies both alternatives with the upstream signer.
[Stateful vector](demo/vectors/deque/shrincs-stateful.json) · [Stateless vector](demo/vectors/deque/shrincs-stateless.json)

| Path | Program B | Signature B | Witness B | Transaction WU | Executed ticks | Default CU |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Stateful | 238 | 660 | 937 | 1,315 | 1,224 | 1,101 |
| Stateless | 235 | 5,777 | 6,051 | 6,429 | 5,764 | 6,215 |

Both signed spends use the raw program and omit the annex and compute
declaration. Their physical witnesses contribute `164 + W` CU each.
With [compact Zstd](p2mr-program-compression.md), the stateful program
item takes 236 bytes and the witness takes 935 bytes, funding 1,099 CU.
The stateless spend stays raw.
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
