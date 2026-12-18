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

A 197-byte RegScript program verifies a standard 7,856-byte Pure
SLH-DSA-SHA2-128s signature on the spending input’s TapSighash. Before
funding the P2MR output, the wallet puts a 32-byte commitment to its
public key and signing context in the program. At depth one, the full
8,220-byte witness covers the work of checking any valid signature
without an annex.
[FIPS 205](https://csrc.nist.gov/pubs/fips/205/final)

## Copyright

This document is licensed under BSD-3-Clause.

## Motivation

The signer only needs the standard FIPS 205 Pure interface. It signs
the transaction digest in a Bitcoin-specific context, and the wallet
can copy the signature into the witness in its original byte order.
All wallets can use the same verifier template by replacing that one
32-byte commitment.

## Specification

### Key and leaf commitment

Let `PK = PK.seed || PK.root`, with 16 bytes per field. Let `C` be the
30 ASCII bytes `Bitcoin/P2MR/SLH-DSA-SHA2-128s`. Form two 64-byte
strings, `seedpad = PK.seed || zero(48)` and
`header = PK || 0x00 || 0x1e || C`. Here `zero(n)` denotes `n` zero
bytes. Set `K = SHA256(seedpad || header)`.

To construct the Script for `PK`, replace bytes **22 through 53
inclusive** of the listing below with the raw 32 bytes of `K`. Offsets
start at zero. The program is always 197 bytes, including the literal.
The register leaf executes these bytes directly. Its native
`REPEAT` instruction reads a count and the byte length of a body stored
once in the program. The register VM executes and charges that body on
each iteration. The register Script draft specifies instruction decoding,
witness reads, failure conditions and charges. [Register Script](register-script.md)

The register leaf's version
`0xda` is provisional. With that version the TapLeaf hash is
`TaggedHash("TapLeaf", 0xda || 0xc5 || program)`, where `0xc5` is the
CompactSize encoding of 197. Place the leaf at depth 0 through 128 in
the P2MR tree. [Register leaf entry](register-script.md#entry-and-exit)

### Script

The listing is the complete Script for public key
`bd86c68a6a04bfcbde0f22a2a27c18b70f887ea7ea351c4b7ed9d210e116b77b`.
Read the hex bytes in order, omitting whitespace and comments beginning
with `#`. Each `REPEAT` gives its last zero-based ordinal and its body's byte
length. In the comments, `i` is the innermost loop index, `r0` through
`r14` are byte-string registers, and `push(b0)` appends a result to memory region 0.

```text
01 10 23 00                       # memory region 0: 35 fixed 16-byte slots, zero routines
02 40                             # READ r2, 64 bytes (seedpad)
04 10                             # READ r4, 16 bytes (PK.seed)
05 10                             # READ r5, 16 bytes (PK.root)
03 20                             # READ r3, 32 bytes (Pure-mode context prefix)
11 20 04 02 04 05 03              # HASH r1, 32 bytes, from seedpad || header
c1 ff 20                          # VERIFY_EQUAL r1, following 32-byte literal K
9f 73 e2 d3 e6 08 72 cf d1 30 90 74 d4 95 79 0a
87 b9 0f c8 7d 43 59 e4 43 e1 e1 e2 7d c7 2b d4
06 10                             # READ r6, 16 bytes (R)
d7 00                             # SIGHASH r7, SIGHASH_DEFAULT
11 20 05 06 04 05 03 07           # HASH r1, 32 bytes, from R || header || r7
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
50 06 49                          # REPEAT 6, body length 73 (hypertree)
6e 03 02 30 09                    #   JOIN r14, seedpad || layer ordinal || tree
9c 0d 00 04 20                    #   DIGITS r12, 32 four-bit digits from r13, starting at bit 0
a0 0c 0f 02                       #   SUM_ABS r0, sum(15 - digit) over r12, into 2 bytes
90 00 04 04 03                    #   DIGITS r0, 3 four-bit checksum digits from r0, starting at bit 4
6c 02 0c 00                       #   JOIN r12, message digits || checksum digits
50 22 12                          #   REPEAT 34, body length 18 (WOTS+)
30 cc 00 01 01                    #     SLICE r0, one byte at byte i of r12
06 10                             #     READ r6, 16 bytes (one signature chain state)
ef 06 00 0f 6f 05 0e 10 0a 23 30  #     CHAIN to stack, state r6, start r0, end 15, prefix
                                  #       r14 || 0x00 || keypair || zero(3) || chain ordinal
1d 10 05 0e 11 0a 28 a2           #   HASH r13, 16 bytes, r14 || 0x01 ||
                                  #                    keypair || zero(8) || 35 stack endpoints
6b 03 0e 12 24                    #   JOIN r11, r14 || 0x02 || zero(4)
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

In this program, `CHAIN` and `PATH` use four-byte big-endian address
fields and keep the first 16 bytes of each SHA-256 digest. `CHAIN` hashes
`prefix || step || state` for steps from the start digit through 14.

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

Serialize `seedpad || header || signature` as one 7,984-byte
witness item. Append the 197-byte program,
the P2MR control block, and the annex if present. The signature is in
FIPS 205 order: `R`, 14 FORS openings, then seven layers each containing
35 WOTS+ states and nine XMSS siblings. With a depth-one control block
and no annex, the serialized input witness is 8,220 bytes. Lengths
and the witness item count below are hexadecimal CompactSize encodings.

```text
03  fd301f <7984-byte stream>  c5 <197-byte program>  21 <33-byte control block>
```

### Alternative key openings

The playground includes three unpadded depth-one spends using the same
Pure context and 7,856-byte signature format. Changing the program changes
the TapLeaf and signing digest, so each example has its own signature.

| Key opening | Raw program B | Compact Zstd item B | Witness prefix B | Full witness B (raw / selected) |
|---|---:|---:|---:|---:|
| Witness-supplied | 197 | — | 128 | 8,220 / 8,220 |
| Embedded | 287 | 238 | 0 | 8,184 / 8,133 |
| Reconstructed | 227 | — | 0 | 8,122 / 8,122 |

The embedded verifier loads the padded seed, public seed, root and Pure
context prefix as literals. The reconstructed verifier loads the public seed
once and appends four 12-byte zero segments to form the padded seed. Both
authenticate their constants through the TapLeaf. Their witness stream begins
with the signature's randomizer. The compact column includes the
selector. A dash means the encoder produced no compressed candidate.
The embedded item also saves two bytes in its CompactSize length.
Encoded lengths depend on key bytes. [Encoding rules](p2mr-program-compression.md)

## Rationale

The public-key commitment authenticates the padded seed and Pure-mode
header together. Reusing those bytes across hash operations keeps the
program independent of the key apart from its 32-byte commitment.
Reading the seed, root and context prefix directly saves two program
bytes over slicing the header. Forming `seedpad || layer || tree` once
per layer and using it in all three address types saves four more.
Counted loops follow the fixed FORS and hypertree geometry. The chain
steps within each iteration depend on the digest and account for the
variation in validation work.

On the same signature and signing digest, the 203-byte and 197-byte
programs produced the same 2,116 SHA-256 inputs and 4,299 compression
blocks. The shorter program spent 5,961 work units, down from 5,979.
Its inner `CHAIN` resolves five prefix segments per invocation, up
from two. Two Apple M4 runs measured a 3.6% and 4.5% increase in median
paired thread CPU time. Each run used 13 rotating batches of 256 native
verifications with leaf authentication supplied by the benchmark. The
second run reversed the program order. Both used the unpadded signature
and digest at revision `0b8487f5`.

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

At revision `e93dc658`, Lean follows the historical flat 199-byte program from the authenticated
input's default TapSighash through all fourteen FORS trees and seven
XMSS layers to the final root comparison. For every 32-byte public
key, `SLH.accepted_verifies` proves that an accepted witness verifies
under the independent Pure SHA2-128s specification on that digest, or
exhibits two distinct openings of the committed key header.
The 197-byte program and RegScript interpreter are outside that proof.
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
`652e344fbd552836a4a0afc49c845264abbbedf93f6cf9e7eb7aeb8bb51f5286`
and TapLeaf hash
`3eb28f188d1be0a0572bc93eddcc57c5bfe94926568e0d014fc77a655777d131`.
The 8,220-byte depth-one witness contributes 8,384 CU, or 33,536 ticks,
without an annex. Each WOTS+ chain hashes a 102-byte preimage and has
five prefix segments. For `R` rounds in total, verification costs
`3,894 + 2R + G` ticks, where `G` sums
`ceil(5 × max(r − 1, 0) / 8)` over the individual chain lengths `r`.
For one WOTS+ signature, let `C` be the sum of the 32 message
digits' remaining rounds. Its three checksum digits encode `C` in
base 16 and require another `45 − digit_sum(C)` rounds. For
`0 ≤ C ≤ 480`, the total `C + 45 − digit_sum(C)` reaches 510 at
`C = 480` (`0x1e0`). The seven layers therefore use at most 3,570
rounds across 245 chains. Each chain has at most 15 rounds and adds at most
nine ticks to `G`. This bounds verification by 13,239 ticks and leaves
at least 20,297 ticks from the default contribution.
[Register work accounting](register-script.md#work-accounting)

| Signed example | Rounds | Nonempty chains | Executed ticks | Annex payload | Serialized witness |
| --- | ---: | ---: | ---: | ---: | ---: |
| With annex | 1,845 | 230 | 8,688 | 6,689 B | 14,912 B |
| Without annex | 1,860 | 230 | 8,731 | 0 B | 8,220 B |

Both signatures use the listed key. The unpadded spend leaves 24,805 ticks in its budget.
[Signed vector](demo/vectors/fips205_deque_spend.json) ·
[Test transaction](demo/fips205_spend.py) · [Compiler](demo/register_fips205.py) ·
[Spend tests](demo/test_register_stack.py)
