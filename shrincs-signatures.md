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
**910-byte** raw witness. A wallet that has exhausted those positions or
lost its signing records can still spend with a **6,031-byte** witness.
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

Prepend `01 10 20` to the stateful instruction body and `01 10 23` to the stateless body. These directories reserve respectively 32 and 35 fixed 16-byte endpoints in memory region 0. Concatenate the hexadecimal octets below, replacing each bracketed name
with its 16-byte public key component verbatim. Whitespace adds no bytes.
The programs embed all 48 public key bytes plus the 12-byte encoded
context `000a || "bitcoin-tx"`. In the stateful program, the third
constant combines that context with `sl_root` into a 28-byte payload.
Its three `CONST` payloads therefore total 60 bytes, or 66 bytes with
their instruction headers.

**Stateful program S (208-byte body, 211 bytes with directory)**

```text
2010 <seed> 2210 <sf_root> 231c000a626974636f696e2d7478 <sl_root>
6102002dd4000501c581f70610070168030527071ddf0600020803041d9f0600
0d08680201080a022c01161daf080c0d280a9d1afb00ae0d0000ce81f02c0110
6903080c27501f0e3ecd00010b10ef0b0e0f6f0209302c01111b8f080c299f2c
01122a011f50072406103e370701530e04046602060b66020b0637070007450a
3003011bef010527070c2906cb02
```

**Stateless program F (212-byte body, 215 bytes with directory)**

```text
233c <seed> <sl_root> 000a626974636f696e2d7478 <sf_root>
34830010358310106202042dd7000001c081ff0610117f060307189706040124
39388c243a28b7096b05021009130a50090f3c48000d4c300c0d047f0b0c8d6f
ff1def021009140a28895004476b06023009100a239c1afb00a00c0f01900013
046c020c0050220e30cc00010610ef06000f6f020b301def023009110a28a26b
0502300912247d0b0a096f0d3a29370939390037cd05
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

Both signed vectors spend the same 100,000-satoshi P2MR prevout and pay 90,000 satoshis back to its scriptPubKey, `522098b49c1b3145e0b38ed358ab8a4a3b0440516833997564fd2bd8ff7d9e69c13d`. The reproducible test key is specific to these vectors. The stateful path uses index 143. The generator verifies both alternatives with the upstream signer.
[Stateful vector](demo/vectors/deque/shrincs-stateful.json) · [Stateless vector](demo/vectors/deque/shrincs-stateless.json)

| Path | Program B | Signature B | Witness B | Transaction WU | Executed ticks | Default CU |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Stateful | 211 | 660 | 910 | 1,288 | 1,171 | 1,074 |
| Stateless | 215 | 5,777 | 6,031 | 6,409 | 5,907 | 6,195 |

Both signed spends use the raw program and omit the annex and compute
declaration. Their physical witnesses contribute `164 + W` CU each.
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
