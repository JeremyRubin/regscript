```
  BIP: ?
  Layer: Consensus (soft fork)
  Title: Wide REPEAT for P2MR Register Script
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: P2MR Register Script
```

## Abstract

Use `WIDEREPEAT` when a loop body needs more than the 255 bytes allowed
by `REPEAT`. Both instructions run the body one through 256 times and
share the same nesting and work limits.
[Register Script](register-script.md)

## Deployment

This extension can activate separately from Register Script. Before
activation, a base scan that reaches `51` at an instruction boundary
in a routine or main accepts the whole leaf immediately as `SUCCESS`.
After activation, `51` at any instruction boundary denotes `WIDEREPEAT`.
The verifier checks the loop’s length and contents and applies its
execution rules. Wallets must wait for activation before relying on a
wide loop for authorization.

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

A `SIGHASH` with `CODEPOSITION` inside `WIDEREPEAT` uses its physical
header offset on every visit, just as in `REPEAT`.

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
161 and 32,801 work units respectively.

## Rationale

A 4,000,000-byte program needs 22 bits to address its bytes. A
three-byte length covers that range directly. Keeping the last
ordinal in its own byte permits all 256 visit counts at every body
length. Reserving the five-byte header for bodies of at least 256
bytes keeps short loops in the three-byte `REPEAT` form and gives
each body length a single encoding.

A long sequence may need only a few visits. Splitting it into adjacent
short loops runs the first part several times before running the
second part once. That can change data dependencies and the order of
witness reads. A wide loop preserves the order within each visit and
stores the body once in the decoded program. Compression alone can
save witness bytes but leaves repeated copies in the decoded program.

## Verification

Lean checks the C reader's function bodies with Clang. It proves that
the three-byte arithmetic matches the wire value, proves the length
round trip and range admission, and connects a decoded loop to the base
execution and expanded layout rules. The C harness checks the reader's
bounds and exact acceptance condition for symbolic header bytes. The
experimental replay checks the complete walker with wide bodies.

[C reader](interpreter/widerepeat.h) ·
[Lean refinement](lean/RegScript/CSourceWideRepeat.lean) ·
[C harness](interpreter/proofs/widerepeat.c) ·
[Experimental walker patch](studies/stark/wide-repeat.patch)

```sh
(cd lean && lake build RegScript.CSourceWideRepeat)
cbmc --64 --z3 --bounds-check --pointer-check --unsigned-overflow-check \
  --slice-formula --drop-unused-functions \
  interpreter/proofs/widerepeat.c interpreter/memory.c
```

## References

[Comparative benchmarks of repeat loop efficiency gains](studies/stark/lookback/README.md#repeat-body-length-and-visit-count)
