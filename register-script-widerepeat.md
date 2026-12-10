  BIP: ?
  Layer: Consensus (soft fork)
  Title: Wide REPEAT for P2MR Register Script
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: P2MR Register Script

## Abstract

This optional extension adds `WIDEREPEAT` for loop bodies that exceed
the 255-byte limit of Register Script's `REPEAT`. Both instructions
support one through 256 visits and share the same nesting and work
limits. [Base Register Script draft](register-script.md)

## Deployment

This extension can activate separately from Register Script and
framed program compression. The base rules treat `51` at an instruction
boundary as a `SUCCESS` marker. After this extension activates, `51`
is `WIDEREPEAT` at every instruction boundary in a Register Script
program. If framed compression is also active, apply this rule to the
decoded program. The outer compression envelope retains its own
framing rules. [Framed program compression](register-script-compression.md)

The extension restricts a subset of spends accepted by the base rules.
An otherwise well-framed program that reaches a `51` instruction during
the base structural scan succeeds at that byte. Wallets must wait for
extension activation before relying on a wide loop for authorization.

## Wire format and execution

| Field | Encoding |
| --- | --- |
| Opcode | One byte `51` |
| Last ordinal | One unsigned byte |
| Body length `L` | Three unsigned little-endian bytes |
| Body | Exactly `L` bytes |

Require `L ≥ 256`. The body must fit within its enclosing byte
range. The program size limit applies to the entire program. A missing
operand, invalid length, or overrun of the enclosing range fails the
scan before it enters the body. A length of 255 bytes or less uses the
base `REPEAT` encoding.

Scan the body once for instruction framing and `SUCCESS`. At most four
loops may enclose any instruction, counting both `REPEAT` and
`WIDEREPEAT` toward the same limit. Apply the base limit on IF nesting.

On execution, debit one dispatch unit and `ceil(L / 8)` units for
entry. Execute the body once for each ordinal from zero through the
last ordinal, inclusive, charging each body instruction normally.
An unaffordable debit fails the input. Exit after the last visit and
restore the enclosing ordinal, if any.

`SIGSITE` treats `WIDEREPEAT` like `REPEAT`. The header occupies no
instruction index. The expanded layout includes the body
`last_ordinal + 1` times. The 4,000,000-byte program limit, four loop
levels and 256 visits per level still bound the layout below
`2^54`. The base four-byte signature-site limit still applies.

## Examples

| Header bytes | Meaning |
| --- | --- |
| `51 00 00 01 00` | One visit over a 256-byte body |
| `51 ff 00 01 00` | 256 visits over a 256-byte body |
| `51 07 00 00 01` | Eight visits over a 65,536-byte body |
| `51 00 ff 00 00` | Fails because the declared body is 255 bytes |
| `51 00 00 01` followed by end of range | Fails because the length is truncated |

For the first two examples, a body of 128 repetitions of `c0 20`
compares the initially empty `r0` to the empty string. Execution costs
161 and 32,801 work units respectively, before any source charges for
compressed frames.

## Rationale

A 4,000,000-byte program needs 22 bits to address its bytes. The
three-byte length covers that range directly and gives a five-byte
header. Keeping the last ordinal in its own byte permits all 256 visit
counts at every valid body length. Changing the length has no effect
on the ordinal representation or the `SIGSITE` multiplication bound.

A program can need to repeat an instruction sequence whose decoded
length exceeds 255 bytes even when it needs only a few visits. Inlining
the sequence duplicates the decoded body. Splitting it into adjacent
short loops changes the order in which instructions run across visits.
That transformation must preserve data dependencies, witness reads,
and the effects of executed instructions.
A wide body preserves the instruction order and the state passed
between visits. Compression can reduce the size of repeated bytes on
the wire. A loop also avoids duplicating those bytes in the decoded
program.

The body-length field and the visit count address different needs.
Nested ordinary loops can express many visits to a short body within
the existing depth limit, while a wider length lets one loop hold a
long instruction sequence. Both forms still pay for each executed
body instruction.

## Verification

Lean checks the C reader's function bodies with Clang. It proves that
the three-byte arithmetic matches the wire value, proves the length
round trip and range admission, and connects a decoded loop to the base
execution and expanded layout rules. The C harness checks the reader's
bounds and exact acceptance condition for symbolic header bytes. The
experimental replay checks the complete walker with wide bodies.

For the compression extension, Lean proves that reads across a frame
boundary return the same length bytes as a contiguous read. The framed
loop theorem accounts for the header loads and charges. It proves that
the loop model invokes the supplied body for ordinals zero through the
encoded last ordinal, carries the cache and work balance between visits,
and restores the enclosing range and ordinal on exit.
[C reader](interpreter/widerepeat.h) ·
[Lean refinement](lean/RegScript/CSourceWideRepeat.lean) ·
[Framed length proof](lean/RegScript/CSourceLookbackRead.lean) ·
[Framed loop proof](lean/RegScript/CSourceLookbackRepeatEntry.lean) ·
[C harness](interpreter/proofs/widerepeat.c) ·
[Experimental walker patch](studies/stark/wide-repeat.patch)

```sh
(cd lean && lake build RegScript.CSourceLookbackRepeatEntry)
cbmc --64 --z3 --bounds-check --pointer-check --unsigned-overflow-check \
  --slice-formula --drop-unused-functions \
  interpreter/proofs/widerepeat.c interpreter/memory.c
```

## References

[Comparative benchmarks of repeat loop efficiency gains](studies/stark/lookback/README.md#repeat-body-length-and-visit-count)
