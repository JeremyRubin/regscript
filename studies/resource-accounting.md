```
  BIP: ?
  Layer: Consensus (soft fork)
  Title: Shared Script Resource Accounting
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: 360
```

> **Historical design study.** The candidate suite uses [Register Script](../register-script.md).

## Abstract

This proposal specifies one witness-funded work counter for executable P2MR
Compressed Tapleaves. Signature checks, existing hash opcodes and the
proposed sighash, vector-SHA256, bit-unpacking and indexed SHA256
operations draw from that counter. The numerical tariff below is illustrative
and requires block-level benchmarks before activation.

## Copyright

This document is licensed under BSD-3-Clause.

## Motivation

A compressed Tapleaf can execute many opcode positions from a short encoded
Script. A vector hash can process more than one stack item per position,
while an unpack call can push many numeric items. Separate expansion and
opcode-position limits do not bound all work of a mixed Script. A shared
counter ties that work to bytes the input carries in its witness and charges
existing hash opcodes as well as new ones.

## Specification

### Scope

These rules concern executable P2MR `V_COMPRESSED` leaves. Basic P2MR, existing
P2TR leaves, and unknown leaf versions retain their existing rules. A later
deployment could extend the same accounting to other contexts, but must say
so explicitly.

For each input, let `w` be the serialized byte length of its physical witness,
including the item count, item lengths, encoded Script, control block, stack
items, and any annex. `w` is the same value used for the BIP 342 signature
opcode budget. The [Compressed Tapleaf](compressed-tapleaf.md) decoder
separately enforces
`max(0, L-E) <= w` and at most `w` decoded opcode positions, where `E` and
`L` are the encoded and expanded Script lengths.

### One work counter per input

Initialize one work counter to `50 + w`. Before an expensive opcode performs
its work, validate its operands, compute its complete debit with checked
arithmetic, and fail if that debit exceeds the counter. Subtract the debit
once. Conditional branches that do not execute an opcode do not debit work.
The debit is semantic and does not change when a node caches a hash or
signature message. Nonempty BIP 342 `OP_CHECKSIG`, `OP_CHECKSIGVERIFY`, and
`OP_CHECKSIGADD` invocations use their existing 50-unit debit from this same
counter. Empty signatures retain their existing behavior.

The following **illustrative** tariff gives the reference models a
reproducible budget. For a SHA256 message of `m` bytes, set
`B(m) = ceil((m + 9)/64)`, including padding.

| Executed operation | Illustrative debit |
| --- | ---: |
| `OP_PUSHSIGHASH` | `25` |
| `OP_SHA256V(k,m)` | `B(m) + ceil(k/8)` |
| `OP_SHA256V_CHAINS` | `1 + ceil((p + 2*n)/8) + rounds*H1` |
| `OP_SHA256V_PATH` | `1 + ceil((p + 1 + depth)/8) + hash_leaf*H1 + depth*H2` |
| `OP_UNPACK(bit_width,count)` | `count + ceil(bit_width*count/8)` |
| Nonempty `OP_CHECKSIG`, `OP_CHECKSIGVERIFY`, `OP_CHECKSIGADD` | `50` |
| Existing `OP_SHA256`, `OP_SHA1`, `OP_RIPEMD160` | `B(len(a))` |
| Existing `OP_HASH256`, `OP_HASH160` | `B(len(a)) + 1` |

The separate [scoped authorization delegation](../scoped-authorization-delegation.md)
proposal adds no Script opcode or debit to this work counter. It resolves
transaction-local delegation requirements from P2MR ancestor hashes computed
during commitment validation. Its scan and memory bounds require separate
full-node benchmarking.

For [`OP_SHA256V`](sha256v.md), `k` is the number of stack items and `m`
is their total byte length. Its one-shot SHA256 call hashes the raw ordered
concatenation internally and returns a selected digest prefix. The
illustrative `ceil(k/8)` term charges segment handling even for empty
items; `B(m)` charges the complete SHA256 compression blocks regardless
of output length. Both terms must be reserved before hashing. At its
candidate limits of 64 items and 1,024 aggregate bytes, this debit is at
most 25 units. The work tariff needs full-node measurements of many small
segments as well as long inputs before consensus assignment.

For the two indexed operations, let `p` be the prefix segment count,
`b` the total prefix bytes, `width` the encoded width of each address
field, and `size` the state or node width in bytes. Let
`H1 = B(b + 2*width + size) + ceil((p + 3)/8)` and
`H2 = B(b + 2*width + 2*size) + ceil((p + 4)/8)`. These charge one
full raw SHA256 invocation with one or two child segments respectively.
For chains, `n` is the lane count and `rounds = sum(end - start[i])`.
For a path, `depth` counts the siblings and `hash_leaf` is zero or one.
Each operation pays its setup charge even when it performs zero hashes.
The full debit applies even when a validator caches the SHA256 state
for a shared prefix. [Indexed SHA256 operations](indexed-sha256.md)

For [`OP_UNPACK`](unpack.md), `count` is the number of numeric symbols and
`bit_width` is each symbol's width from one through 16 bits. Its charge
covers both stack output and bit extraction; the maximum under the draft
bounds is 768 units. The input must be an existing stack item of at most
520 bytes, and the combined main and altstack after output must stay
within 1,000 elements. `OP_UNPACK` performs no hash. An application that
first hashes with `OP_SHA256V` pays both debits independently.

The existing hash opcodes need a charge in this leaf. Otherwise an attacker
could use the newly available decoded-opcode allowance to perform far more
hashing than the new opcodes' meter permits. A final schedule must price the
different hash functions, stack operations, and transaction sighash work
against measured worst-case validation time; one SHA256 compression block is
only a starting unit. It must also specify how every future expensive opcode
interacts with this counter.

`OP_PUSHSIGHASH` pushes the raw 32-byte BIP 341/342 Script-path digest.
Its 25-unit debit assumes the validator computes the TapLeaf hash once
during P2MR commitment verification, retains it in the spend context, and
reuses BIP 341 transaction-wide signature-message subhashes. An
implementation that rehashes the encoded Script, transaction aggregates,
or a `SIGHASH_SINGLE` output per call can take far more time. Every
executed call pays the full debit even if the implementation caches its
result. The final tariff must be checked against cold and warm caches,
all hash types, repeated calls, and alternative validation strategies.

The [Compressed Tapleaf study](compact-fips205.md) gives measured debits
and worst-case witness funding for signed spends using this schedule.

## Rationale

### Block-level bound and its limits

Every input has at least 41 non-witness bytes (36-byte outpoint, one-byte
empty `scriptSig` length, and four-byte sequence), contributing at least
164 weight units. Its work-counter initialization, `50 + w`, is therefore
smaller than that input's minimum weight contribution, `164 + w`. Summed
over all `V_COMPRESSED` inputs in a valid block, the initial counters are at
most 4,000,000 units. This is an upper bound on the *candidate meter*, not
on SHA256 compression blocks or measured time.
Actual block validation also parses transactions, checks commitments,
interprets Script, and performs noncharged operations. The repetition rule
separately bounds expanded Script bytes by twice the sum of physical witness
bytes and decoded opcode positions by that sum.

Annex bytes may increase `w` and buy validation work under this rule. They
also consume block weight and are committed to by the applicable signature
message. A signer that budgets with an annex chooses it before computing
the signature. A wallet that budgets by choosing a longer leaf encoding
must choose it before funding the output, since the TapLeaf hash commits
to the encoded bytes.
The 1,000-item stack bound applies independently to an unpack call before
it emits any symbols.

## Activation Requirements

Before assigning consensus constants, benchmark worst-case blocks that
simultaneously exhaust expansion, opcode-position, and work allowances.
Include nested compressed bodies, 520-byte unpack operands, vector
SHA256 calls with 64 small or empty items and with 1,024 total bytes,
maximum-length indexed chains and paths, zero-round chains with many
lanes, maximum numeric-symbol output, many distinct `OP_CODESEPARATOR`
positions, a complete compressed signature-verification workload, cold and
warm sighash caches, parallel input validation, transaction-local delegation
scans, and peak memory.
Test the exact Bitcoin Core implementation,
including spent-output lookup and physical-witness accounting. The Python
model establishes deterministic semantics and an exact FIPS 205 spend size;
it cannot establish a safe block validation time.

## Backward Compatibility

The shared counter would activate only for the new P2MR `V_COMPRESSED` leaf.
It does not alter validation of P2TR, basic P2MR, or other P2MR leaf versions.
Before activation, older nodes authenticate an unknown P2MR leaf but do not
execute its Script. Wallets must wait for the compressed leaf and any opcodes
their Scripts require to activate before funding outputs that rely on them.

## Reference Implementation and Test Vectors

The Python [Script interpreter](../demo/script_vm.py) implements the illustrative
counter and records both debits and SHA256 compression blocks. The
[Compressed Tapleaf spend tests](../demo/test_compact_alternatives.py) exercise
the complete transaction, encoded leaf, canonical signature elements,
Script execution, and illustrative primitive debits. [Primitive model
tests](../demo/test_sha256v.py), [indexed hash tests](../demo/test_indexed_vm.py)
and [unpack tests](../demo/test_unpack.py) check their individual debits. These
tests do not validate the tariff's safety for activation. The [OpenSSL
adapter](../demo/fips205_adapter.py) and [ACVP cases](../demo/test_fips205_acvp.py)
check exact FIPS signature semantics; they do not benchmark Bitcoin Core.
