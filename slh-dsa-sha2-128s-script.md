```
  BIP: ?
  Layer: Applications
  Title: Compact SLH-DSA-SHA2-128s P2MR Script
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: 360
```

## Abstract

A 157-byte RegScript program verifies a standard 7,856-byte Pure
SLH-DSA-SHA2-128s signature on the spending input’s TapSighash.
The program contains the public key and selects a fixed signing
context. The witness stream contains only the signature. At depth
one, the full 8,052-byte witness covers the work of checking any
valid signature without an annex.
[FIPS 205](https://csrc.nist.gov/pubs/fips/205/final)

## Copyright

This document is licensed under BSD-3-Clause.

## Motivation

The signer only needs the standard FIPS 205 Pure interface. It signs
the transaction digest in a Bitcoin-specific context, and the wallet
can copy the signature into the witness in its original byte order.
All wallets can use the same verifier template by replacing its two
16-byte public key fields.

## Specification

### Key and leaf commitment

Let `PK = PK.seed || PK.root`, with 16 bytes per field. Let `C` be the
30 ASCII bytes `Bitcoin/P2MR/SLH-DSA-SHA2-128s`. The program selects
[`SLH128sPurePrefix`](register-script.md#constants-and-witness-reads)
with `SPECSTR push(m0) 6` to obtain `0x00 || 0x1e || C`.
Write `zero(n)` for `n` zero bytes.

To construct the Script for `PK`, replace bytes **3 through 18** in
the listing below with `PK.seed` and bytes **21 through 36** with
`PK.root`. Both ranges are inclusive and start counting at zero.
The program is always 157 bytes, including the two literals.
The register leaf executes these bytes directly. Its native
`REPEAT` instruction reads a count and the byte length of a body stored
once in the program. The register VM executes and charges that body on
each iteration. The register Script draft specifies instruction decoding,
witness reads, failure conditions and charges. [Register Script](register-script.md)

The register leaf's version
`0xda` is provisional. With that version the TapLeaf hash is
`TaggedHash("TapLeaf", 0xda || 0x9d || program)`, where `0x9d` is the
CompactSize encoding of 157. Place the leaf at depth 0 through 128 in
the P2MR tree. [Register leaf entry](register-script.md#entry-and-exit)

### Script

The listing is the complete Script for public key
`365f224f169181455107bc2bdd16476c1c44a8856cf167c1ad46fb97cc24ac03`.
Read the hex bytes in order, omitting whitespace and comments beginning
with `#`. Each `REPEAT` gives its last zero-based ordinal and its body's byte
length. In the comments, `i` is the innermost loop index, `r0` through
`r14` are byte-string registers, and `push(m0)` appends a result to memory region 0.

```text
00                                # default memory layout, zero routines
24 10                             # CONST r4, PK.seed
36 5f 22 4f 16 91 81 45 51 07 bc 2b dd 16 47 6c
25 10                             # CONST r5, PK.root
1c 44 a8 85 6c f1 67 c1 ad 46 fb 97 cc 24 ac 03
06 10                             # READ r6, 16 bytes (R)
df 36                             # SPECSTR push(m0), SLH128sPurePrefix
df 00                             # SIGHASH push(m0), SIGHASH_DEFAULT
11 9f 06 04 05 81                 # HASH r1, 32 bytes, from R || PK || pop(m0):2
18 9d 06 04 01 24                 # HASH r8, 30 bytes, from R || PK.seed || r1 || zero(4)
39 38 aa 36                       # SLICE r9, 54 bits at bit 170 of r8, into 8 bytes (tree)
3a 28 e7 09                       # SLICE r10, 9 bits at bit 231 of r8, into 4 bytes (keypair)
50 06 59                          # REPEAT 6, body length 89 (hypertree)
6e 04 04 2d 30 09                 #   JOIN r14, PK.seed || zero(48) || layer ordinal || tree
53 30 00 1b                       #   IF i, empty true body, 27-byte ELSE (FORS at layer 0)
6b 03 0e 13 0a                    #     JOIN r11, r14 || 0x03 || keypair
50 0d 0c                          #     REPEAT 13, body length 12 (FORS)
3c 9f 8b                          #       SLICE r12, 12 bits at bit 12*i of r8, into 2 bytes
4c b0 8c 0c                       #       JOIN_BITS r12, (i << 12) | r12, into 4 bytes
7f 8b cf 8c 6f                    #       PATH push(m0), prefix r11, index r12, hash leaf, depth 12
1d af 0e 14 0a 28 8d              #     HASH r13, 16 bytes, r14 || 0x04 || keypair ||
                                  #                      zero(8) || pop(m0):14
9f 7c fb                          #   DIGITS push(m0), 32 four-bit digits from bit 0 of r13
a0 c0 79                          #   REDUCE L1 r0, sum(15 - digit) over m0[0], into 2 bytes
d0 c0                             #   BYTEREV r0, put the most significant checksum byte first
9f 00 13 04                       #   DIGITS push(m0), 3 four-bit digits from bit 4 of r0
6c 01 81                          #   JOIN r12, pop(m0):2 (message digits || checksum digits)
50 22 0a                          #   REPEAT 34, body length 10 (WOTS+)
ef df 3d 0f 6f 0e 10 0a 23 30     #     CHAIN push(m0), witness, start r12[i], end 15, prefix
                                  #       r14 || 0x00 || keypair || zero(3) || chain ordinal
1d af 0e 11 0a 28 a2              #   HASH r13, 16 bytes, r14 || 0x01 || keypair ||
                                  #                    zero(8) || pop(m0):35
6b 03 0e 12 24                    #   JOIN r11, r14 || 0x02 || zero(4)
7d 8b ad 09 6f                    #   PATH to r13, prefix r11, index keypair, start at r13, depth 9
3a 29 37 09                       #   SLICE r10, low 9 bits of tree, into 4 bytes (next keypair)
39 7f 97                          #   SLICE r9, high 55 bits of tree, into 8 bytes (next tree)
cd 05                             # VERIFY_EQUAL r13, r5 (computed XMSS root equals PK.root)
```

`READ` consumes the next bytes from the witness stream. `SLICE` and
`DIGITS` count bits from the most significant end and encode unsigned
values in big-endian order. Each digit occupies one byte. `REDUCE` writes
its checksum in little-endian order. `BYTEREV` restores the FIPS 205
digit order before `DIGITS` reads the checksum.
`HASH` hashes its ordered segments with SHA256 and retains the requested
number of leading bytes. Each `pop(m0):k` consumes the `k` most recent
results in insertion order.

In this program, `CHAIN` and `PATH` use four-byte big-endian address
fields and keep the first 16 bytes of each SHA-256 digest.
Each [`CHAIN`](register-script-introspection.md#chain-inputs)
reads one 16-byte state from the witness and selects the starting
digit from `r12` by chain ordinal. It hashes `prefix || step || state`
for steps from the starting digit through 14. A digit of 15 leaves
the state unchanged and still consumes all 16 bytes.

`PATH` reads siblings nearest the leaf first. For FORS it first hashes
`prefix || zero(4) || index || secret`. At each height starting at one,
it orders the current node and sibling by the low bit of the index
(current node first for zero), shifts the index right one bit, and hashes
`prefix || height || shifted_index || left || right`. Execution succeeds
when all checks pass, the work budget suffices, the witness stream is
exhausted and the final root equals the committed public root. [Register interpreter](demo/register_vm.py)

### Signing and witness

Sign the 32-byte digest `d` with the FIPS 205 Pure interface and context
`C`. The `SIGHASH` instruction computes
`d = TaggedHash("TapSighash", 0x00 || SigMsg(0x00, 1) || TapLeafHash || 0x00 || 0xffffffff)`.
The extension commits to this leaf, uses key version zero and sets the
code-separator position to its default. Choose any annex before signing.
[BIP 341](https://github.com/bitcoin/bips/blob/master/bip-0341.mediawiki#common-signature-message) · [BIP 342](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#signature-validation)

Serialize the signature as one 7,856-byte witness item. Append the
157-byte program, the P2MR control block and the annex if present.
The verifier reads the signature in FIPS 205 order. It consumes
16 bytes for `R`, then 14 FORS openings of 13 elements each and
seven layers of 35 WOTS+ states and nine XMSS siblings each. Every
element is 16 bytes, so the stream contains exactly
`16 × (1 + 14 × 13 + 7 × (35 + 9)) = 7,856` bytes.

At depth one without an annex, the serialized input witness is
8,052 bytes. Lengths and the witness item count below are hexadecimal
CompactSize encodings.

```text
03  fdb01e <7856-byte signature>  9d <157-byte program>  21 <33-byte control block>
```

At depth zero the one-byte control block reduces the witness to
8,020 bytes. The program needs no sibling to supply key material.

### Alternative key openings

The [two fixed-slot comparisons](demo/vectors/fips205_fixed_openings.json)
use the same Pure context and 7,856-byte signature format as this
template. All three depth-one spends use a single signature item
and no annex. Changing the program changes the TapLeaf and signing
digest, so each example has its own signature.

| Key opening | Raw program B | Compact Zstd item B | Full witness B (raw / selected) |
|---|---:|---:|---:|
| This template | 157 | — | 8,052 / 8,052 |
| Embedded | 263 | 214 | 8,160 / 8,109 |
| Reconstructed | 201 | — | 8,096 / 8,096 |

The embedded verifier loads the padded seed, public seed, root and Pure
context prefix as literals. The reconstructed verifier loads the public seed
once and appends one 48-byte zero segment to form the padded seed. Both
authenticate their constants through the TapLeaf. The compact column
includes the selector. A dash means the encoder produced no compressed candidate.
The embedded item also saves two bytes in its CompactSize length.
Encoded lengths depend on key bytes. [Encoding rules](p2mr-program-compression.md)

## Rationale

The TapLeaf authenticates the two 16-byte public key fields and the
selector for the fixed Pure signing prefix. The verifier can therefore
read the signature starting at byte zero of the witness stream. It
needs no separate key opening. The single-byte program length and
single signature item keep framing to six bytes at depth one.

The verifier forms `PK.seed || zero(48) || layer || tree` once per
layer in `r14`. FORS runs only at layer zero and uses that same prefix.
The nested WOTS+ loop can then use its own ordinal to select a digit
and construct the chain address.

The [default bank](register-script.md#storage-reservation) provides
1,000 slots of up to 520 bytes each. This program empties the bank
between four groups of values. The signing prefix and digest occupy
64 bytes, the FORS roots 224 bytes, the digits 35 bytes and the
35 WOTS+ endpoints 560 bytes. A device that recognizes the template
can reuse 560 bytes of payload storage across these groups. Registers,
metadata and hash workspace are separate.

The FORS and hypertree loops have fixed counts. The message and
checksum digits at each layer determine each chain’s round count
and thus the variable part of the execution cost.

## Security Considerations

For an honestly generated key, this template checks the FIPS 205
verification equation for the fixed context and transaction digest.
Given binding transaction and leaf commitments, an accepting spend
on a digest never submitted to the signing oracle yields a
fresh-message forgery for Pure SLH-DSA-SHA2-128s. Transactions with
the same covered fields can share a digest. Other spending
paths in the output have their own authorization conditions. The
reduction states the assumptions, signature-query bound and scope of
the equivalence. [Conditional reduction](fips205-reduction.md)

## Backward Compatibility

Spending according to this template requires activation of P2MR and
the register leaf. The leaf version and work tariff used for the test
vector are experimental.

## Verification

The [signed-spend replay](lean/ReplaySpends.lean) authenticates the
leaf, recomputes the transaction digest and compares the work receipt
with the reference implementation. It also extracts the public key
from the program and checks the signature independently with
`SLH128s.verify`.

The theorem `SLH.accepted_verifies` concerns a distinct template that
commits to a key header. For every 32-byte public key it follows the
default TapSighash through fourteen FORS trees and seven XMSS layers.
Acceptance implies verification by the independent Pure SHA2-128s
specification on that digest or two distinct openings of the header.
The theorem does not cover this 157-byte template or its interpreter.
[Transaction digest proof](lean/RegScript/SLHTransaction.lean) ·
[Verifier and key-opening theorem](lean/RegScript/SLHAuthorization.lean)

The two-spend theorem compares accepted spends using the same public
key and signature bytes. It proves that their signed messages agree
or exhibits a concrete exceptional event in the key commitment,
message hash, FORS or hypertree computation.
[Two-spend theorem](lean/RegScript/SLHSpends.lean) ·
[Exceptional events and assumptions](lean/README.md#does-the-slh-dsa-signature-bind-the-transaction-digest)

## Test Vector and Reference Implementation

The listed program has SHA256 digest
`fc508aa6693c6af4276e2e41d3673149da88796c5a574965f4008a1de22b132c`
and TapLeaf hash
`4be884c7de2ed1ec563406a399a3d9d94ad17c1d98f7fbfb2ed23c75c1c13ee7`.
The 8,052-byte depth-one witness funds 8,216 CU, or 32,864 ticks,
without an annex. Each WOTS+ chain hashes a 102-byte preimage and has
five prefix segments. For `R` rounds in total, verification costs
`2,933 + 2R + G` ticks, where `G` sums
`ceil(5 × max(r − 1, 0) / 8)` over the individual chain lengths `r`.
For one WOTS+ signature, let `s` be the sum of the 32 message
digits' remaining rounds. Its three checksum digits encode `s` in
base 16 and require another `45 − digit_sum(s)` rounds. For
`0 ≤ s ≤ 480`, the total `s + 45 − digit_sum(s)` reaches 510 at
`s = 480` (`0x1e0`). The seven layers therefore use at most 3,570
rounds across 245 chains. Each chain has at most 15 rounds and adds at most
nine ticks to `G`. This bounds verification by 12,278 ticks and leaves
at least 20,586 ticks from the default allowance.
[Register work accounting](register-script.md#work-accounting)

| Signed example | Rounds | Nonempty chains | Executed ticks | Annex payload | Serialized witness |
| --- | ---: | ---: | ---: | ---: | ---: |
| With annex | 1,740 | 235 | 7,450 | 6,689 B | 14,744 B |
| Without annex | 1,950 | 224 | 8,007 | 0 B | 8,052 B |

Both signatures use the listed key. The unpadded spend dispatches 392
instructions and leaves 24,857 ticks in its budget.
[Signed vector](demo/vectors/fips205_deque_spend.json) ·
[Test transaction](demo/fips205_spend.py) · [Compiler](demo/register_fips205.py) ·
[Spend tests](demo/test_register_stack.py)
