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

A RegScript output could require the same key bytes committed to by a
P2WPKH output. This draft assigns two existing `SUCCESS` markers in
the RegScript leaf (`0xda`) to check RIPEMD-160 and SHA-1 commitments.
Composing SHA-256 with RIPEMD-160 checks HASH160. Activation is open.
[Base RegScript draft](register-script.md)

## Motivation

The creator of the new output can copy the 20-byte HASH160 commitment
without knowing the key. On spend, the RegScript program can check both
the exact key encoding against that commitment and a signature from
the revealed key. The same interoperability problem arises when another
system has already chosen RIPEMD-160 or SHA-1 for its commitment.
[BIP 16](https://bips.dev/16/) · [BIP 141](https://bips.dev/141/#p2wpkh)

## Specification

Apply the base rules for `0xda`, including its directory, `BUDGET`,
admission charges, execution limits and transport checks. This proposal
changes only the meaning of `bD 10` and `bD 0d`. Before activation
either header ends the base scan with `SUCCESS`, before the selector.
After activation scan the two-byte header and one scalar source selector
at every instruction boundary, including in unused routines. A missing
selector fails that scan. The header `bD 0f` remains a `SUCCESS` marker
for every destination.

To execute the instruction, read the selected string of `L` bytes, with
`L` in 0 through 520. Debit the work and write the 20 digest bytes in
standard order. Destination `D` names register 0–14 or, for `f`, a push
to memory region 0 that fails when the memory region is full. Apply the ordinary selector,
destination, and failure rules.
[Operand encoding](register-script.md#encoding-and-operands) ·
[RIPEMD-160 specification](https://homes.esat.kuleuven.be/~bosselae/ripemd160.html) ·
[SHA-1 and SHA-256 specification](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf)

| Encoding | Instruction | Result | Additional ticks |
| --- | --- | --- | --- |
| `bD 10 a` | `RIPEMD160 D a` | RIPEMD-160 of `a` | `1 + B(L) + ceil(B(L)/4)` |
| `bD 0d a` | `SHA1 D a` | SHA-1 of `a` | `1 + B(L)` |

Here `B(L) = ceil((L + 9)/64)` counts padded compression blocks.
Add one tick for dispatch. For the empty operand selected with `20`
and a register destination, RIPEMD160 costs four ticks and SHA1
costs three ticks. [Base work accounting](register-script.md#work-accounting)

### Checking a Bitcoin HASH160 commitment

Use the base [`HASH` instruction](register-script.md#op-hash) to
produce all 32 bytes of SHA256. Feed those raw bytes directly into
RIPEMD160. For example, with the public key in `r1` and the result
in `r0`, an upgraded program can use the following two instructions.

```text
HASH r0 32 r1;
RIPEMD160 r0 r0;
```

The encoding is `10 3f 01 b0 10 00`. Reusing `r0` for both results
keeps `r1` intact. For one register input of length `L` the first
instruction costs `1 + U(1) + U(1) + B(L) + U(1)` ticks, including
dispatch and vector traversal. The second costs four ticks because
`B(32) = 1`. For a 33-byte public key the pair costs nine ticks,
excluding program admission and any subsequent comparison.

## Rationale

**Commitment size.** New protocols can already commit to the first 20
bytes of SHA-256 with `HASH r0 20 r1;`. Both choices save 12 bytes per digest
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

**Why compose HASH160?** A dedicated instruction would save three
program bytes and one dispatch for a scalar input. Composition reuses
the existing work prices and the destination register. It also keeps
one fewer opcode in the scanner, interpreter and proofs. Direct SHA-1
needs its own interoperability case.

## Test vectors

After activation each main fragment writes a digest to `r0` on the
`0xda` leaf. Prefix it with `00` for an empty directory,
and supply an empty witness stream. With input `abc`, first load `r0`
with `20 03 61 62 63`, then replace the source selector `20` with `00`.
The last row checks the composition. Its second instruction always
reads the full digest from `r0`.

| Main for empty input | Digest of empty input | Digest of ASCII `abc` |
| --- | --- | --- |
| `b0 10 20` | `9c1185a5c5e9fc54612808977ee8f548b2258d31` | `8eb208f7e05d987a9b044a8e98c6b087f15a0bfc` |
| `b0 0d 20` | `da39a3ee5e6b4b0d3255bfef95601890afd80709` | `a9993e364706816aba3e25717850c26c9cd0d89d` |
| `10 3f 20 b0 10 00` | `b472a266d0bd89c13706a4132ccfb16f7c3b9fcb` | `bb1be98c142444d7a56aa3981c3942a978e4dc33` |

## Backward compatibility and deployment

This extension can activate by soft fork. The authenticated program,
TapLeaf hash, signature context and input allowance stay the same. The
original rules already admit the marked program after the common checks.
Upgraded nodes can require additional framing, execution and debits,
all within the same allowance. Recognizing a digest instruction never
changes the amount reserved by this or any other input.

Older nodes should keep marked programs out of their mempools. They can
accept them in blocks under the original rules without executing any
digest instruction. Wallets must wait for enforcement before relying
on these checks. [RegScript deployment](register-script.md#backward-compatibility-and-deployment) ·
[BIP 360](https://bips.dev/360/)

## Copyright

This document is licensed under BSD-3-Clause.
