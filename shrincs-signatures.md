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

This BIP specifies a P2MR output for a SHRINCS public key. Its two
Register Script leaves verify the balanced depth-eight stateful signature
(BXMSS-8) and the stateless SHRINCS signature. A key has 256 distinct
stateful signing positions. A wallet can spend using the stateless path
after exhausting those positions or losing its signing state. The full
witness is 923 bytes on the stateful path and 6,047 bytes on the stateless
path, in each case without an annex. [SHRINCS specification][scheme] ·
[Register Script](register-script.md)

## Copyright

This specification, its Register Script implementation and its signed
spend vectors are licensed under BSD-3-Clause. The upstream SHRINCS
draft and reference signer are separately available under
`CC0-1.0 OR MIT`. [SHRINCS license][upstream-license]

## Motivation

A single one-time key gives its holder one compact signing opportunity.
A wallet may need to sign several independent spends under the same key,
including replacements for transactions that never confirm. BXMSS-8
authenticates 256 one-time keys to a single root. Its fixed eight-node
authentication path makes every stateful signature the same size. Putting
each verifier in a separate TapLeaf lets the spender reveal only the
program for the chosen signature.

## Specification

### Keys and output

Use the key generation and signature algorithms of SHRINCS BIP draft
version 0.2.0, with the two-byte stateful structure `01 08` (balanced,
depth eight). Parse the 48-byte public key as `seed || sl_root || sf_root`,
three 16-byte strings in wire order. The nested trees authenticated by
these roots use SHRINCS addressing and child ordering. [SHRINCS algorithms][scheme]

Let `S` and `F` be the exact programs below and `v` be the Register
Script leaf version (provisionally `0xe8`). In these formulas, `CS` is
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

Concatenate the hexadecimal octets below, replacing each bracketed name
with its 16-byte public key component verbatim. Whitespace adds no bytes.
The programs embed all 48 public key bytes plus the 12-byte encoded
context `000a || "bitcoin-tx"`. In the stateful program, the third
constant combines that context with `sl_root` into a 28-byte payload.
Its three `CONST` payloads therefore total 60 bytes, or 69 bytes with
their instruction headers.

**Stateful program S (224 bytes)**

```text
b00010 <seed> b20010 <sf_root> b3001c000a626974636f696e2d7478 <sl_root>
6105002f2f2f23d4000501c5ff01f70610070168030527071d20060600020803
041d200406000d08680201080a02bc0001161d1005080c0d280a9d0d000420ae
0d0001ceff01f0bc0001106903080c27501f0f3ecd0001010b10ef0b0e0f6f02
0930bc0001111b1004080c2c9fbc000112ba00011f500721bf150b0f103e0707
0101bf180e3707000701450a3003011b1007010527070c2c81cb02
```

**Stateless program F (231 bytes)**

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
selected leaf, hash type `0x00` (`SIGHASH_DEFAULT`) and initial
signature site `0xffffffff`. Both programs compute `m` in the VM.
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

The pinned SHRINCS draft targets NIST security category 1 and gives its
stateless parameter set a budget of 2⁴⁰ signatures per public key. A
draft security analysis gives reductions and concrete bounds for the
scheme. It has not yet been sufficiently peer reviewed or independently
audited. A Lean formalization of those proofs is also a draft; the
published machine-checked libshrincs result covers WOTS+C under a
specified known-message experiment, not the complete SHRINCS scheme.
The budget describes the signing volume assumed in the parameter
selection. SHRINCS uses a custom
SLH-DSA parameter set. Standard SLH-DSA-SHA2-128s has a separate
verifier in this suite. [SHRINCS security target and parameters][scheme] ·
[Draft security analysis](https://github.com/SHRINCS/Security-Analysis) ·
[Lean draft](https://github.com/SHRINCS/Security-Analysis/pull/1) ·
[WOTS+C formalization](https://github.com/SHRINCS/libshrincs) ·
[Standard FIPS 205 verifier](slh-dsa-sha2-128s-script.md)

## Backward Compatibility

This application requires P2MR and the Register Script leaf version.
Wallets relying on these spending conditions must wait for both to be
enforced.

## Verification

The Register Script equivalence theorem applies to both published
leaf templates. Lean checks acceptance and work accounting for the
two signed spends. The application tests check the specified byte
templates and exercise leaf-proof and transaction binding for those
spends. The underlying SHRINCS security proof and the wallet's
stateful position management are separate obligations.
[Interpreter theorem](register-script.md#verification) ·
[Lean spend replay](lean/check_spends.py) · [Two-leaf tests](demo/test_shrincs_spend.py)

## Reference Implementation and Test Vectors

The signed vectors spend the same 100,000-satoshi P2MR prevout and pay
90,000 satoshis back to the same scriptPubKey,
`522003ad24cb09713df7dff9c3b48c50555934892b5ffb5ac785c0db5677bb020930`.
They include the public key, unsigned transaction, programs, complete
proofs, digests and signatures. They are alternative spends of this
prevout. Their signing key derives from the published SHRINCS-GSR
fixture seed and is public test material. The stateful vector uses
index 143. The stateless vector uses
the upstream signer's optional 16 bytes of all-zero randomness.
[Signed vectors](demo/vectors/shrincs_spend.json) ·
[Program assembler](demo/shrincs_gsr.py)

| Path | Program B | Signature B | Witness B | Transaction WU | Work used | Work bound | Work available |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Stateful | 224 | 660 | 923 | 1,301 | 891 | 896 | 4,348 |
| Stateless | 231 | 5,777 | 6,047 | 6,425 | 4,416 | 5,567 | 24,844 |

Both transactions omit the annex. The available work is `656 + 4W`,
where `W` is the serialized input witness length. On the stateful path
the 32 radix-16 digits sum to 240, leaving exactly 240 chain rounds.
The verifier spends 856 fixed units plus one for each nonempty chain
and each set bit in the eight-bit leaf index. The stateless bound is
2,842 fixed units plus at most 510 rounds and 35 nonempty chains per
hypertree layer. Each bound covers every valid signature for its branch. [Work derivation](studies/gsr.md#language-and-cost-model) ·
[Register Script tariff](register-script.md#work-accounting)

Run `python3 demo/shrincs_spend.py` from the repository root to verify
both transactions offline. Supply the reference implementation from
SHRINCS BIP draft version 0.2.0 with `--reference` to regenerate the JSON
vector and independently verify both signatures:

```sh
python3 demo/shrincs_spend.py --reference /path/to/bip-XXXX/impl/shrincs.py > /tmp/shrincs_spend.json
cmp /tmp/shrincs_spend.json demo/vectors/shrincs_spend.json
```

The historical GSR
comparison uses an earlier SHRINCS draft. [Offline replay](demo/shrincs_spend.py) ·
[Historical comparison](studies/gsr.md#reproduce-the-comparison)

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
