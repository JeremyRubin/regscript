```
  BIP: ?
  Layer: Consensus (soft fork)
  Title: Framed Program Compression for P2MR Register Script
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: P2MR Register Script
```

## Abstract

This optional extension lets a Register Script leaf carry its program in
independently decodable LZ4 frames. The wire representation determines
the TapLeaf hash and witness weight. The decoded representation determines
the instructions. Frame indexing and expansion draw from the input's
existing work balance.
[Base Register Script draft](register-script.md)

## Deployment

This extension can be activated separately from Register Script. Under
the base rules, `f4` at an instruction boundary is a `SUCCESS` marker.
After extension activation, a leading `f4` in an authenticated
`V_REGISTER` program item selects `OP_DECOMPRESS`. A malformed envelope
fails the input. Other outer program items follow the base rules.
The decoded bytes are ordinary bytecode. In that bytecode, `f4` at an
instruction boundary retains its `SUCCESS` meaning.

The extension restricts a subset of spends the base rules accept.
Wallets must wait for extension activation before relying on compressed
leaves for authorization. After activation, all validators enforcing
the extension apply the same rules. Wallets may still use raw leaves.

## Wire format

Authenticate the exact witness program item under the normal TapLeaf
commitment before processing the envelope. The transaction signature
digest commits to that same TapLeaf hash.

| Field | Encoding |
| --- | --- |
| Tag | One byte `f4` |
| Decoded length `D` | Four bytes, unsigned little-endian, at most 4,000,000 |
| Frame size exponent `s` | One byte, either 14, 15 or 16 |
| Frame records | Exactly `ceil(D / 2^s)` records, in decoded program order |

Each record begins with a four-byte unsigned little-endian word. Bit 31
selects raw bytes. The low 31 bits give the nonzero payload length `E`.
Exactly `E` bytes follow. All frames except the last decode to `2^s`
bytes. The last decodes to the remaining length. A raw payload must
already have its frame's exact decoded length. There are no trailing
bytes after the final record. A zero-length program has no records.
The base physical witness size limit still applies.

A compressed payload is one LZ4 block with fresh history. Read a token
whose high nibble is the literal length code and whose low nibble is the
match length code. Each length code of 15 requires extension bytes. Add
each extension byte to the length and continue while that byte is 255.
The first byte below 255 ends the extension. Copy the specified literal
bytes from the payload.

If there are bytes left after the literals, read a two-byte unsigned
little-endian match distance. Require it to be in
`1..min(16,384, bytes already decoded in this frame)`. The match length
is four plus the match length code, including any extension. Copy from
that distance behind the current output, advancing one byte at a time
so a match may reuse bytes it just produced. At least 12 decoded bytes
must remain before a match starts, and the match must leave at least
five bytes for final literals.

The final sequence ends after its literals. It consumes the payload
exactly and brings output to the declared frame length. If a match
preceded it, the final sequence contains at least five literals.
The match nibble of a literal-only final sequence is unused.
Reject truncated fields, output overruns and invalid distances.

## Work accounting

The input starts with the base `656 + 4W` balance. Here `W` is the
physical serialized witness size with the framed program item. The tag
does not incur an instruction dispatch. Debit one unit per frame record
when indexing the envelope, including raw records.

A compressed frame expansion debits

```text
ceil(encoded payload bytes / 8) + ceil(decoded frame bytes / 8) + sequences
```

The byte charges are due before expansion. Debit one unit before
processing each LZ4 sequence, including the final literal-only sequence.
An unaffordable charge fails the input. A 4 KiB payload that decodes to
16 KiB in 20 sequences costs 2,580 units per expansion, plus the record's
one-time index debit.

Use one logical resident frame per input. Initially the slot is empty.
Accessing the resident frame has no extra charge. A miss replaces it
and charges for expansion if the new frame is compressed. A raw frame
takes the slot and is served from its witness bytes. Implementations can
retain more data and must compute the same debits as this logical slot.

During the structural scan, visit all frames once in increasing order.
Scan under the base bytecode rules. After finding `SUCCESS`, finish
validating all frame payloads and paying their charges before accepting.
If the scan completes without a marker, execution starts at decoded
offset zero with the last visited frame still resident.

During execution, visit frames covering an instruction's header and
operands in ascending decoded offset order. For `IF` and `REPEAT`, read
the control header and operand fields at entry. Read each selected body
as it executes. Skipped bodies do not require execution reads. Branch
targets and loop back edges are decoded offsets. This allows a loop to
pay for the same compressed frame again after eviction. For
`SIGSITE here` and `SIGSITE here register`, make an additional forward
visit to every decoded frame through the same logical slot. Charge the
base signature-site debit using the decoded program length. The
signature-site index follows the base bytecode rules.

## Calibration and limitations

The base block ceiling of 16,000,000 work units also bounds compressed
expansion to 128,000,000 charged decoded bytes per block. Indexing,
encoded bytes, sequences and VM execution reduce the reachable total.
A smaller wire encoding also supplies less initial credit. Wallets can
compare fully funded spends including any annex before committing to a
leaf. Small leaves can grow from the frame headers alone.

On an Apple M4, the experimental one-frame implementation exercised
refills between 16, 32 and 64 KiB frames. Near-budget workloads with
long distance-two matches decoded about 125–126 MB in 96–98 ms.
Workloads with dense four-byte matches decoded about 34 MB in 56–58 ms.
These are medians of five prototype checks including fixture setup and
commitment checking. The prototype used wider loop bodies for the
stress test. The figures cover those workloads. Mixed operations,
late rejection and other hardware still need validation measurements.
[Base pricing calibration](studies/pricing/README.md#block-scale-measurements)

## Copyright

This document is licensed under BSD-3-Clause.
