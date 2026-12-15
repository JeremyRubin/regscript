```
  BIP: ?
  Layer: Consensus (soft fork)
  Title: Legacy Cryptographic Hashes for RegScript
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: 360, P2MR Register Script
```

## Abstract

This optional extension lets a RegScript program verify an existing
RIPEMD-160, SHA-1 or Bitcoin HASH160 commitment. It proposes a separate
P2MR leaf version with the instruction encodings used in earlier drafts.
The version number and activation are open. [Base RegScript draft](register-script.md)

## Motivation

A protocol may already know the HASH160 of a serialized public key or
redeem script. A RegScript spending condition could require the same
preimage, for example to bind a new protocol to a key identified by a
P2WPKH output. This requires the exact byte serialization used for the
original commitment. Spending the original output follows its own Script
rules. Direct RIPEMD-160 and SHA-1 serve protocols where a counterparty
or another system has already fixed a commitment with that particular
hash. [BIP 16](https://bips.dev/16/) · [BIP 141](https://bips.dev/141/#p2wpkh)

## Specification

Apply the declared-deque RegScript rules to the authenticated extension
leaf with one change. For the three encodings below, replace the base
structural rejection rule with the following instruction definitions.
All bytes are hexadecimal. At an instruction boundary, the scanner reads
the two-byte header and one scalar source selector, including inside
routine definitions. On execution, read the source as a byte string of length
`L` from 0 through 520, debit the work, and write the 20 digest bytes
in standard digest order. Destination nibble `D` selects register 0–14
or a strict push to bank 0 for `f`. The ordinary selector, destination,
and failure rules apply. [Operand encoding](register-script.md#encoding-and-operands) ·
[RIPEMD-160 specification](https://homes.esat.kuleuven.be/~bosselae/ripemd160.html) ·
[SHA-1 and SHA-256 specification](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf)

| Encoding | Instruction | Result | Additional work units |
| --- | --- | --- | --- |
| `bD 0c a` | `RIPEMD160 a` | RIPEMD-160 of `a` | `1 + B(L) + ceil(B(L)/4)` |
| `bD 0d a` | `SHA1 a` | SHA-1 of `a` | `1 + B(L)` |
| `bD 0f a` | `HASH160 a` | RIPEMD-160 of the 32 raw bytes of SHA-256 of `a` | `1 + B(L) + 1 + B(32) + 1` |

Here `B(L) = ceil((L + 9)/64)` counts padded compression blocks.
The proposed prices carry forward the earlier tariff. Add the base
dispatch unit and any inline bank-source charge. For an empty operand
selected with `20` and a register destination, the total charges are 4,
3 and 6 units respectively. [Base work accounting](register-script.md#work-accounting)

## Rationale

**Commitment size.** New protocols can already commit to the first 20
bytes of SHA-256 with `HASH 20`. Both choices save 12 bytes per digest
relative to a full SHA-256 commitment. They yield different bytes, so
only the original algorithm can verify an existing commitment. An ideal
160-bit digest offers about 80 bits of generic collision resistance.

**Collision and preimage security.** SHA-1 has practical chosen-prefix
collisions. A party that can choose two objects before commitment may
be able to open the same digest in two ways. Opening an independently
fixed digest requires a preimage. The published collision result does
not establish such a preimage attack or an attack on RIPEMD-160.
[Leurent and Peyrin, USENIX Security 2020](https://www.usenix.org/conference/usenixsecurity20/presentation/leurent)

**Validation cost.** Four million native digest calls on reusable
520-byte buffers took 0.675 s for SHA-256, 0.697 s for SHA-1 and
4.276 s for RIPEMD-160 (Apple M4, median of five runs). In that
measurement RIPEMD-160 cost 6.3 times as much as SHA-256. SHA-1's time
was close to SHA-256's. A consensus work price would need measurements
across implementations and CPUs, including HASH160's fixed 32-byte
second stage. These timings cover the digest service alone.
[Benchmark and samples](studies/normalized-ops/README.md#capacity-and-digest-cost)

**Which instructions merit inclusion?** A demonstrated HASH160 use case
could justify exposing only the composed operation. Conversely, if
direct RIPEMD-160 is needed, a program can compose it with base SHA-256
in two instructions. The dedicated HASH160 form saves one dispatch and
keeps the intermediate digest inside the instruction. Direct SHA-1 needs
its own interoperability case. Each extra primitive adds a consensus
dependency, test vectors and a work price for validators to maintain.
The base leaf already covers fresh hashlocks, short key commitments and
double SHA-256.

## Test vectors

Each main fragment writes a digest to `r0` in the proposed extension
leaf. Prefix it with `00 00` for an empty bank and routine directory,
and supply an empty witness stream. With input `abc`, first load `r0`
with `b0 00 03 61 62 63`, then select it with `00` in place of `20`.

| Main for empty input | Digest of empty input | Digest of ASCII `abc` |
| --- | --- | --- |
| `b0 0c 20` | `9c1185a5c5e9fc54612808977ee8f548b2258d31` | `8eb208f7e05d987a9b044a8e98c6b087f15a0bfc` |
| `b0 0d 20` | `da39a3ee5e6b4b0d3255bfef95601890afd80709` | `a9993e364706816aba3e25717850c26c9cd0d89d` |
| `b0 0f 20` | `b472a266d0bd89c13706a4132ccfb16f7c3b9fcb` | `bb1be98c142444d7a56aa3981c3942a978e4dc33` |

## Backward compatibility and deployment

Base RegScript (`0xda`) fails its structural scan on these three
operation bytes. Re-enabling those same encodings in that leaf would
accept previously invalid spends. A distinct version permits separate
soft-fork activation under the P2MR future-leaf rules. The leaf version
is part of the TapLeaf commitment, so a wallet must choose the version
before funding and use it when signing. An authenticated unknown leaf
can succeed before activation. Wallets must wait for enforcement before
relying on these checks. [RegScript deployment](register-script.md#backward-compatibility-and-deployment) ·
[BIP 360](https://bips.dev/360/)

## Copyright

This document is licensed under BSD-3-Clause.
