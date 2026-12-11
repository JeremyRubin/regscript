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

This document specifies a 199-byte P2MR leaf program that verifies a
Pure SLH-DSA-SHA2-128s signature on the spending input's TapSighash.
Every public key uses the same program except for one 32-byte literal.
The program operates on the standard 7,856-byte signature in wire order.
[FIPS 205](https://csrc.nist.gov/pubs/fips/205/final)

## Copyright

This document is licensed under BSD-3-Clause.

## Motivation

A wallet can construct the leaf by substituting a key commitment into a
fixed byte string. A FIPS 205 signer needs only the transaction digest
and the application context.

## Specification

### Key and leaf commitment

Let `PK = PK.seed || PK.root`, with 16 bytes per field. Let `C` be the
30 ASCII bytes `Bitcoin/P2MR/SLH-DSA-SHA2-128s`. Form two 64-byte
strings, `seedpad = PK.seed || zero(48)` and
`header = PK || 0x00 || 0x1e || C`. Here `zero(n)` denotes `n` zero
bytes. Set `K = SHA256(seedpad || header)`.

To construct the Script for `PK`, replace bytes **12 through 43
inclusive** of the listing below with the raw 32 bytes of `K`. Offsets
start at zero. The program is always 199 bytes, including the literal.
The register leaf executes these bytes directly. Its native
`REPEAT` instruction reads a count and the byte length of a body stored
once in the program. The register VM executes and charges that body on
each iteration. The register Script draft specifies instruction decoding,
witness reads, failure conditions and charges. [Register Script](register-script.md)

The register leaf's version
`0xe8` is provisional. With that version the TapLeaf hash is
`TaggedHash("TapLeaf", 0xe8 || 0xc7 || program)`, where `0xc7` is the
CompactSize encoding of 199. Place the leaf at depth 0 through 128 in
the P2MR tree. [Register leaf entry](register-script.md#entry-and-exit)

### Script

The listing is the complete Script for public key
`fc063526ea0aaf65b6527dcb8735035104c49b6c674b2b438d1dcd61d8fe9fb5`.
Read the hex bytes in order, omitting whitespace and comments beginning
with `#`. Each `REPEAT` gives its last zero-based ordinal and its body's byte
length. In the comments, `i` is the innermost loop index, `r0` through
`r14` are byte-string registers, and `stack` is the result destination.

```text
02 40                             # READ r2, 64 bytes (seedpad)
03 40                             # READ r3, 64 bytes (header)
11 20 02 02 03                    # HASH r1, 32 bytes, from r2 || r3
c1 ff 20                          # VERIFY_EQUAL r1, following 32-byte literal K
04 d8 fa f8 b1 ab 31 cc c5 65 24 c1 53 95 1d f5
53 55 d1 7e a1 26 34 a7 ca 98 ab fd 38 82 fb 34
34 82 00 10 10                    # SLICE r4, bytes 0..15 of r2 (PK.seed)
35 83 10 10 10                    # SLICE r5, bytes 16..31 of r3 (PK.root)
06 10                             # READ r6, 16 bytes (R)
d7 00                             # SIGHASH r7, SIGHASH_DEFAULT
11 20 03 06 03 07                 # HASH r1, 32 bytes, from R || header || r7
18 1e 04 06 04 01 24              # HASH r8, 30 bytes, from R || PK.seed || r1 || zero(4)
39 08 aa 36 08                    # SLICE r9, 54 bits at bit 170 of r8, into 8 bytes (tree)
3a 08 e7 09 04                    # SLICE r10, 9 bits at bit 231 of r8, into 4 bytes (keypair)
6b 05 02 10 09 13 0a              # JOIN r11, seedpad || 0x00 || tree || 0x03 || keypair
50 0d 10                          # REPEAT 13, body length 16 (FORS)
3c 48 00 0c 02                    #   SLICE r12, 12 bits at bit 12*i of r8, into 2 bytes
4c 30 0c 0c 04                    #   JOIN_BITS r12, (i << 12) | r12, into 4 bytes
7f 0b 0c 8c 6f ff                 #   PATH to stack, prefix r11, index r12, read and hash leaf, depth 12
1d 10 07 02 10 09 14 0a 28 8d     # HASH r13, 16 bytes, seedpad || 0x00 || tree || 0x04 ||
                                  #                    keypair || zero(8) || 14 stack roots
50 06 4d                          # REPEAT 6, body length 77 (hypertree)
6b 06 02 30 09 10 0a 23           #   JOIN r11, seedpad || i || tree || 0x00 || keypair || zero(3)
9c 0d 00 04 20                    #   DIGITS r12, 32 four-bit digits from r13, starting at bit 0
a0 0c 0f 02                       #   SUM_ABS r0, sum(15 - digit) over r12, into 2 bytes
90 00 04 04 03                    #   DIGITS r0, 3 four-bit checksum digits from r0, starting at bit 4
6c 02 0c 00                       #   JOIN r12, message digits || checksum digits
50 22 0f                          #   REPEAT 34, body length 15 (WOTS+)
30 cc 00 01 01                    #     SLICE r0, one byte at byte i of r12
06 10                             #     READ r6, 16 bytes (one signature chain state)
ef 06 00 0f 6f 02 0b 30           #     CHAIN to stack, state r6, start r0, end 15, prefix r11 || i
1d 10 07 02 30 09 11 0a 28 a2     #   HASH r13, 16 bytes, seedpad || i || tree || 0x01 ||
                                  #                    keypair || zero(8) || 35 stack endpoints
6b 05 02 30 09 12 24              #   JOIN r11, seedpad || i || tree || 0x02 || zero(4)
7d 0b 0a 09 6f 0d                 #   PATH to r13, prefix r11, index keypair, start at r13, depth 9
3a 09 37 09 04                    #   SLICE r10, low 9 bits of tree, into 4 bytes (next keypair)
39 09 00 37 08                    #   SLICE r9, high 55 bits of tree, into 8 bytes (next tree)
cd 05                             # VERIFY_EQUAL r13, r5 (computed XMSS root equals PK.root)
```

`READ` consumes the next bytes from the witness stream. `SLICE` and
`DIGITS` count bits from the most significant end and encode unsigned
values in big-endian order. Each digit occupies one byte.
`HASH` hashes its ordered segments with SHA256 and retains the requested
number of leading bytes. A stack operand consumes the specified number
of most recent results, oldest first.

In this program `CHAIN` and `PATH` use four-byte big-endian address
fields and truncate each SHA256 result to 16 bytes. `CHAIN` hashes
`prefix || step || state` for steps from the start digit through 14.
`PATH` reads siblings nearest the leaf first. For FORS it first hashes
`prefix || zero(4) || index || secret`. At each height starting at one,
it orders the current node and sibling by the low bit of the index
(current node first for zero), shifts the index right one bit, and hashes
`prefix || height || shifted_index || left || right`. Execution succeeds
when all checks pass, the work budget suffices, the witness stream is
exhausted and both temporary stacks are empty. [Register interpreter](demo/register_vm.py)

### Signing and witness

Sign the 32-byte digest `d` with the FIPS 205 Pure interface and context
`C`. The `SIGHASH` instruction computes
`d = TaggedHash("TapSighash", 0x00 || SigMsg(0x00, 1) || TapLeafHash || 0x00 || 0xffffffff)`.
The extension commits to this leaf, uses key version zero and sets the
code-separator position to its default. Choose any annex before signing.
[BIP 341](https://github.com/bitcoin/bips/blob/master/bip-0341.mediawiki#common-signature-message) · [BIP 342](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#signature-validation)

Serialize `seedpad || header || signature` as one 7,984-byte
witness item. Append the 199-byte program,
the P2MR control block, and the annex if present. The signature is in
FIPS 205 order: `R`, 14 FORS openings, then seven layers each containing
35 WOTS+ states and nine XMSS siblings. With a depth-one control block
and no annex, the serialized input witness is 8,222 bytes. Lengths
and the witness item count below are hexadecimal CompactSize encodings.

```text
03  fd301f <7984-byte stream>  c7 <199-byte program>  21 <33-byte control block>
```

## Rationale

The public-key commitment authenticates the padded seed and Pure-mode
header together. Reusing those bytes across hash operations keeps the
program independent of the key apart from its 32-byte commitment.
Counted loops follow the fixed FORS and hypertree geometry. The chain
steps within each iteration depend on the digest and account for the
variation in validation work.

## Security Considerations

For an honestly generated key, this template checks the FIPS 205
verification equation for the fixed context and transaction digest.
Given binding transaction, leaf and key commitments, an accepting
spend on a digest never submitted to the signing oracle yields a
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

At revision `e93dc658`, Lean follows the exact 199-byte program from the authenticated
input's default TapSighash through all fourteen FORS trees and seven
XMSS layers to the final root comparison. For every 32-byte public
key, `SLH.accepted_verifies` proves that an accepted witness verifies
under the independent Pure SHA2-128s specification on that digest, or
exhibits two distinct openings of the committed key header.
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
`84b4b8a9f432df0d91b87869ba69fc8f751e5dba958dd9f229a9c48cba3343b2`
and TapLeaf hash
`02eb58eda674413a699d2e037ebac47b7fbaa91ebe2ac342a3f766303650f39d`.
The 8,222-byte depth-one witness supplies 33,544 work units without an
annex. Each WOTS+ chain has an 82-byte invariant prefix. A nonempty
chain pays once for the first full SHA-256 block of its prefix and
once per round for the remaining compression. For `R` rounds across
`A` nonempty chains, the verifier costs `3,886 + R + A` units.
For one WOTS+ signature, let `C` be the sum of the 32 message
digits' remaining rounds. Its three checksum digits encode `C` in
base 16 and require another `45 − digit_sum(C)` rounds. For
`0 ≤ C ≤ 480`, the total `C + 45 − digit_sum(C)` reaches 510 at
`C = 480` (`0x1e0`). The seven layers therefore use at most 3,570
rounds across 245 chains. Verification costs at most 7,701 units,
leaving at least 25,843 units in the witness budget.
[Register work accounting](register-script.md#work-accounting)

| Signed example | Rounds | Nonempty chains | Work units | Annex payload | Serialized witness |
| --- | ---: | ---: | ---: | ---: | ---: |
| Listed key, existing funded spend | 1,830 | 234 | 5,950 | 6,689 B | 14,914 B |
| Second key, unpadded spend | 1,770 | 228 | 5,884 | 0 B | 8,222 B |

The listed key's spend uses the same annex size as the earlier vector. The second key uses the same
199-byte template with its key commitment substituted at bytes 12–43.
Its signature on the annex-free transaction leaves 27,660 units in the
budget.
[Signed vector](demo/vectors/fips205_scalar_199_spend.json) ·
[Test transaction](demo/fips205_spend.py) · [Compiler](demo/register_fips205.py) ·
[Spend tests](demo/test_register_stack.py)
