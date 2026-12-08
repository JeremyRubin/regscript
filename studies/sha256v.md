```
  BIP: ?
  Layer: Consensus (soft fork)
  Title: Bounded SHA256 Over Stack Vectors
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: 360
```

> **Historical design study.** The candidate suite uses [Register Script](../register-script.md).

## Abstract

This proposal defines `OP_SHA256V` for a future P2MR Compressed Tapleaf.
It hashes an ordered vector of existing stack items as one SHA256 message
and pushes a selected prefix of the digest. The concatenated message is
never a Script stack element, so its total length may exceed the existing
520-byte per-element limit. The opcode exposes neither intermediate hash
state nor the concatenated bytes. Its byte and final work charge remain
unassigned.

## Copyright

This BIP is licensed under the BSD-3-Clause license.

## Motivation

Some hash constructions prescribe SHA256 over several independently
authenticated values, with a total message longer than one Script stack
element. For example, FIPS 205 SHA2-128s hashes a 16-byte public seed,
48 zero bytes, a 22-byte compressed address, and 35 sixteen-byte WOTS+
endpoints to obtain a 16-byte public key. The SHA256 message is 646 bytes.
An ordinary `OP_SHA256` cannot hash it under [BIP 342's][bip342]
520-byte element limit. A vector hash can read the existing items in
order and apply SHA256 padding once at the end, without increasing the
element limit.

The operation is a general raw hash of concatenated bytes. It can also
compute the shorter addressed `F`, `H`, and `T_l` hashes and the two SHA256
calls in SHA2-128s `H_msg`. The separate [`OP_UNPACK`](unpack.md) proposal
extracts numeric symbols from the resulting digest. Neither operation
creates addresses, implements WOTS+, or verifies a signature.

## Specification

### Scope and activation

The rule applies only to a separately activated P2MR `V_COMPRESSED`
leaf at Merkle depth greater than zero, as defined by
[Compressed Tapleaf](compressed-tapleaf.md). This proposal assigns no
BIP number, leaf version, opcode byte, or activation height. Deployment
must assign an unused `OP_SUCCESSx` byte and remove it from
unconditional-success processing for this leaf version. Other P2MR leaf
versions and P2TR retain their current rules.

The P2MR TapLeaf commits to the **encoded** Script item `e`; execution
uses its expansion `s`. An occurrence in `s` occupies one decoded
opcode position, including when it is in a parsed but unexecuted branch.
An unexecuted occurrence has no stack effect, operand validation, or work
debit. `OP_SHA256V` does not modify the TapLeaf hash, control block, annex,
or `OP_CODESEPARATOR` position.

### Operands and result

Immediately before execution, the main stack is, bottom to top:

```text
... x_0 x_1 ... x_(k-1) k r
```

Interpret `k` and `r` as minimally encoded, nonnegative ScriptNums of at
most one byte. Require `1 <= k <= 64` and `1 <= r <= 32`. Require at least
`k + 2` stack elements. The `x_i` values are uninterpreted byte strings
and may be empty. Each is subject to the existing 520-byte Script element
limit. Let `m = sum(len(x_i))`; require `m <= 1024`.

Compute exactly:

```text
D = SHA256(x_0 || x_1 || ... || x_(k-1))
y = D[0:r]
```

This is ordinary untagged SHA256 over the raw concatenation in stack
order. No lengths, delimiters, domain tag, or `k`/`r` values enter the
hash message. SHA256 padding is applied **once** to the complete message.
The prefix consists of the first `r` bytes in digest order. Consume the
`k` input items and both numeric operands, then push `y`; leave earlier
main-stack items and the altstack unchanged. The output is at most 32
bytes and therefore satisfies the stack element limit.

Require the two numeric operands, their minimal encodings, all `k`
inputs, each length, the checked total `m`, and sufficient work budget
**before** hashing or changing the stack. A failure invalidates the
Script. For `k = 1` and `r = 32`, the result equals existing `OP_SHA256`
on that item. For one empty input, the result is the requested prefix of
`SHA256("")`.

### Resource debit

The opcode draws from the [shared work counter](resource-accounting.md)
initialized to `50 + w`, where `w` is the serialized size of this input's
physical witness. Define `B(m) = ceil((m + 9)/64)`, the number of SHA256
compression blocks including padding. The **illustrative** debit is

```text
C_SHA256V(k, m) = B(m) + ceil(k / 8).
```

It charges the hash blocks and bounded processing of stack segments.
It ranges from two units for one empty input to at most 25 units for a
1,024-byte message in 64 items. The 646-byte, 38-item WOTS+ example
uses 11 SHA256 compression blocks and debits 16 units under this
illustrative tariff. If its address is supplied as six separate fields,
it uses 43 items and debits 17 units. Validate and reserve the full debit
before the first hash update. A validator may stream the `x_i` directly
into SHA256 and need not allocate an `m`-byte temporary buffer. A cache or
another equivalent implementation does not change the semantic debit.

The item-count bound limits overhead from many short or empty items; the
byte bound limits hashing. The tariff, including its segment surcharge,
requires adversarial full-node benchmarks before it is fixed for
consensus. A SHA256 compression block is a model unit, not a measured
constant-time equivalence for validation work.

## Rationale

### FIPS 205 SHA2-128s use

For the 16-byte state parameter set, [FIPS 205 Section 11.2.1][fips205]
specifies `F`, `H`, and `T_l` as the first 16 bytes of SHA256 over
`PK.seed16 || zero48 || ADRS_c22 ||` one, two, or `l` sixteen-byte
values. The following calls reproduce those hash equations **if** Script
has authenticated every input and its exact width:

| Function | Message bytes | Item count with packed address | `r` |
| --- | ---: | ---: | ---: |
| `F` | 102 | 4 | 16 |
| `H` | 118 | 5 | 16 |
| FORS roots `T_14` | 310 | 17 | 16 |
| WOTS+ public key `T_35` | 646 | 38 | 16 |

The compressed address may instead be supplied as its six ordered
fields of widths 1, 8, 1, 4, 4, and 4 bytes. This adds five items per
call and makes `T_35` use 43, below the 64-item bound. In either form,
Script must verify that the address fields and WOTS+ hash index are the
ones the FIPS algorithms require; `OP_SHA256V` does not do so.

For the fixed Pure-message context in the
[FIPS reduction note](../fips205-reduction.md), the inner `H_msg` hash
can use items `R16`, `PK.seed16`, `PK.root16`, the fixed 32-byte
Pure-message prefix, and the 32-byte transaction sighash, with `k = 5`,
`r = 32`. The outer MGF1 call uses `R16`, `PK.seed16`, the 32-byte inner
digest, and the four-byte zero counter, with `k = 4`, `r = 30`. Since the
SHA2-128s message digest is 30 bytes, its MGF1 output requires only
counter zero. This yields the prescribed `H_msg` bytes; extracting their
FORS and hypertree indices remains a separate Script task.

### Why one atomic call

A separate `INIT`/`UPDATE`/`FINALIZE` interface would expose or persist a
SHA256 midstate and processed-byte count between instructions. This
proposal keeps both private to one operation, so a witness cannot supply
an arbitrary midstate in place of the hash of checked inputs. One call
also gives a deterministic segment count, total size, and debit before
any hashing starts.

## Security Considerations

`OP_SHA256V` intentionally supplies a hash-of-concatenation capability.
It does not output the concatenated bytes, but it can hash caller-chosen
parts. The hash does **not** commit to the division between parts:
`[01 02, 03]` and `[01, 02 03]` hash the same message. Applications
that require a commitment to a vector must enforce field widths or
explicitly include an unambiguous encoding in their hashed items. FIPS
205 has fixed field widths, which a verifier Script must check. Adding
length framing or a domain tag inside this opcode would change the
standard FIPS hash and is outside this proposal.

The `r` value is a prefix length, not a security level. A 16-byte
output offers at most about 64-bit generic classical collision-search
resistance; shorter prefixes provide still less. A signature scheme's
security requires analysis of the **whole** construction and its
assumptions. A Script using this opcode for signature verification
must still enforce the scheme's address, index, checksum, and path checks.

No Script-visible midstate, byte count, or concatenated preimage is
produced. The existing 520-byte limit continues to apply to every
individual operand, initial stack item, and ordinary data push. The
1,024-byte bound concerns only the total message passed internally to
one SHA256 call; it does not uplift the Script element limit.

## Backward Compatibility

Before `V_COMPRESSED` activates, older P2MR nodes authenticate its
encoded item but do not execute it. After that leaf activates, an
unassigned `OP_SUCCESSx` byte still causes success under its specified
rules. Wallets must wait for both the leaf and `OP_SHA256V` activation
before funding a Script that relies on this hash. No transaction or
block serialization changes are made.

## Reference Implementation and Test Vectors

The [Python Script model](../demo/script_vm.py) uses a provisional opcode
byte and an illustrative work tariff. A reference computation is:

```python
from hashlib import sha256

def sha256v(parts: tuple[bytes, ...], prefix_length: int) -> bytes:
    assert 1 <= len(parts) <= 64
    assert 1 <= prefix_length <= 32
    assert all(len(part) <= 520 for part in parts)
    assert sum(map(len, parts)) <= 1024
    h = sha256()
    for part in parts:
        h.update(part)
    return h.digest()[:prefix_length]
```

The [FIPS hash tests](../demo/test_sha256v.py) exercise the standard
`F`, `H`, `T_14`, `T_35`, and `H_msg` preimages and digest lengths.
They also cover empty segments, segment-boundary equivalence,
operand bounds, skipped execution, and budget failure. These
component tests are supplemented by the
[complete FIPS Script tests](../demo/test_compact_alternatives.py). The
model's opcode byte and tariff are not consensus assignments.

[fips205]: https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=56
[bip342]: ../../bip-0342.mediawiki
