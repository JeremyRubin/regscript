```
  BIP: ?
  Layer: Consensus (soft fork)
  Title: Bounded Bit Unpacking for Script
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: 360
```

> **Historical design study.** The candidate suite uses [Register Script](../register-script.md).

## Abstract

This proposal defines `OP_UNPACK` for a future P2MR Compressed Tapleaf.
It extracts a bounded sequence of fixed-width unsigned symbols from one
packed stack item and pushes each as a minimal ScriptNum. The caller
chooses a bit offset, symbol width, count, and bit order. The opcode
does not hash or authenticate the packed item; its byte and final work
charge remain unassigned.

## Copyright

This BIP is licensed under the BSD-3-Clause license.

## Motivation

[`OP_SHA256V`](sha256v.md) can compute the raw hash equations of FIPS 205
SLH-DSA-SHA2-128s, but it returns packed digest bytes. A Script verifier
also needs message digits, FORS indices, and tree-path choices. Keeping
hashing and bit extraction separate permits the same decoder to inspect
other authenticated byte strings without prescribing a hash domain or
protocol-specific digest layout.

## Specification

### Scope and activation

The rule applies only to a separately activated P2MR `V_COMPRESSED`
leaf at Merkle depth greater than zero, as defined by
[Compressed Tapleaf](compressed-tapleaf.md). This proposal assigns no
BIP number, leaf version, opcode byte, or activation
height. Deployment must assign an unused `OP_SUCCESSx` byte and remove
it from unconditional-success processing for this leaf version. Other
P2MR leaf versions and P2TR retain their current rules.

The P2MR TapLeaf commits to the **encoded** Script item `e`; execution
uses its expansion `s`. An occurrence in `s` occupies one decoded opcode
position, including in a parsed but unexecuted branch. An unexecuted
occurrence has no stack effect, operand validation, or work debit.
`OP_UNPACK` changes neither the TapLeaf hash nor `OP_CODESEPARATOR`
position handling.

### Operands and result

Immediately before execution, the main stack is, bottom to top:

```text
... data bit_offset bit_width count bit_order
```

Interpret all four numeric operands as minimally encoded,
nonnegative signed-magnitude ScriptNums. `bit_offset` and `count` may
each use at most two bytes; `bit_width` and `bit_order` may each use at
most one byte. Require `len(data) <= 520`, `0 <= bit_offset <=
8*len(data)`, `1 <= bit_width <= 16`, `1 <= count <= 256`, and
`bit_order` equal to zero or one. Require
`bit_offset + bit_width*count <= 8*len(data)` using checked arithmetic.
The data item is otherwise uninterpreted and may contain any bytes.

Number bits of `data` by increasing byte index. When `bit_order = 0`,
bit zero of each byte is its most significant bit, and the first bit of
each symbol is its most significant bit. When `bit_order = 1`, bit zero
of each byte is its least significant bit, and the first bit of each
symbol is its least significant bit. For symbol `i` and bit `j`, with
`0 <= i < count` and `0 <= j < bit_width`, let

```text
p = bit_offset + i*bit_width + j
q = p mod 8
bit(p) = (data[floor(p/8)] >> (7-q)) & 1   if bit_order = 0
bit(p) = (data[floor(p/8)] >> q) & 1       if bit_order = 1

symbol_i = sum(bit(bit_offset + i*bit_width + j)
               * 2^(bit_width-1-j), j=0..bit_width-1)
           if bit_order = 0
symbol_i = sum(bit(bit_offset + i*bit_width + j)
               * 2^j, j=0..bit_width-1)
           if bit_order = 1
```

Consume `data` and all four numeric operands. Push `symbol_0` through
`symbol_(count-1)` as minimal, nonnegative ScriptNums in that order,
leaving the last symbol on top. Zero is the empty item; 128 is `80 00`;
65,535 is `ff ff 00`. The altstack is unchanged. This conversion does
not retain or push a copy of `data`.

Require all operands and their encodings, the bit range, the projected
combined main-stack and altstack count of at most 1,000, and sufficient
work budget **before** changing the stack or extracting any symbol.
Failure invalidates the Script. `OP_UNPACK` does not establish that
`data` was a digest, a signature field, or otherwise authorized.

### Resource debit

The opcode draws from the [shared work counter](resource-accounting.md)
initialized to `50 + w`, where `w` is the physical witness's serialized
byte size. The **illustrative** debit is

```text
C_UNPACK(bit_width, count) = count + ceil(bit_width*count/8).
```

The first term charges for the pushed stack elements; the second charges
for the extracted bit range. The maximum under the specified bounds is
768 units. Every executed call pays its full debit even if a validator
uses word-sized bit extraction. The final tariff requires adversarial
full-node benchmarking, including many small outputs, 16-bit symbols,
near-limit stack counts, and large offsets.

## Rationale

`bit_order = 0` matches the most-significant-bit-first `base_2b`
conversion in [FIPS 205 Algorithm 4][fips205]. Its 12-bit symbols can
represent the 14 SHA2-128s FORS indices, while four-bit symbols can
represent WOTS+ message digits. An offset permits a Script to select
the relevant range of a larger digest. FIPS's 54-bit tree index should
be handled in smaller chunks because ordinary ScriptNums are limited
to four bytes; this opcode does not serialize it into an address.

`bit_order = 1` covers protocols that number bits from the least
significant end of each byte. It is explicit so a Script cannot silently
reinterpret the same packed digest under a different bit convention.
`OP_UNPACK` performs no hashing or length framing.

The explicit count bounds stack growth. Permitting a nonzero offset
avoids requiring a Script to split a packed digest merely to inspect
later fields. The order flag specifies both byte-local bit numbering and
numeric significance, preventing a second implicit endianness choice.

## Security Considerations

The surrounding Script must authenticate `data` and specify the exact
fields and offsets it extracts. Numeric symbols are **not** the original
bytes: for example, the raw byte `80` becomes the two-byte ScriptNum
`80 00`, while a zero byte becomes an empty item. Passing these numeric
encodings to `OP_SHA256V` does not reconstruct the packed input.

`OP_UNPACK` exposes bounded information from any packed stack item,
including a transaction digest supplied by `OP_PUSHSIGHASH`. It can be
combined with comparison, arithmetic, and hash opcodes. This proposal
makes no claim that the resulting language lacks transaction
introspection or hash-of-concatenation capabilities.

A Script using extracted symbols for a WOTS+ signature must also
check or derive the checksum digits and construct the required hash
addresses.

## Backward Compatibility

Before `V_COMPRESSED` activates, older P2MR nodes authenticate its
encoded item but do not execute it. After that leaf activates, an
unassigned `OP_SUCCESSx` byte still causes success under its specified
rules. Wallets must wait for both the leaf and `OP_UNPACK` activation
before funding a Script that relies on this operation. No transaction
or block serialization changes are made.

## Reference Implementation and Test Vectors

The [Python Script model](../demo/script_vm.py) uses a provisional opcode
byte and illustrative work tariff. The [FIPS parsing
tests](../demo/test_unpack.py) cover the 12-bit FORS indices, WOTS+
digits, and the tree and leaf fields of `H_msg`. They also test both
bit orders, offsets, boundaries, stack growth, skipped execution, and
budget failure. The signed application tests also change the supplied
address fields and check that the spend fails. [Complete spend tests](../demo/test_compact_alternatives.py)

[fips205]: https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf
