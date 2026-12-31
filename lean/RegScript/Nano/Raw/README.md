# Scalar and packed Nano receipts

[↑ Nano](../README.md)

[Active](Active.lean) authenticates the physical witness and admits the
program against the supplied balance. It tries the raw item first and
checks the commitment again if it needs the supplied decoder. The path
service supplies authenticated leaf and sibling data for indexed reads.
`RawSpend.Active.verify_eq` proves equality with `BaseMode.active`,
including rejection and every receipt field.

## Public inputs and stream pins

[ActivePins](ActivePins.lean) and [ActivePlan](ActivePlan.lean) project
the transaction, input index, available paths, item, control block,
optional annex and tick allowance from a frame laid out by lengths.
Each path slot has a presence bit, a depth, a leaf and 128 sibling rows.
The compiler specializes the scalar body to the public values and
stream length. Changing the public values can change that body.

`RawSpend.Active.staged_program_eq` covers every stream of the chosen
length with arbitrary initial scratch and output contents. The first
`8*n` pins carry the stream, low bit first within each byte. The next
161 pins form the receipt. From high to low these are the acceptance bit
and five 32-bit words for ticks spent, hash blocks, hash calls,
dispatches and remaining ticks. Rejection gives the
zero receipt. A preflight success marker preserves the balance after
entry and directory charges and skips the stream exhaustion check.

## Running the models

- `--nano-raw` expands the [symbolic receipt](../Symbolic/Receipt.lean)
  into a [scalar gate program](../Symbolic/ReceiptBody.lean). The verified
  vector evaluator executes its numbered gates. Use small programs when
  examining this expansion because a long chain of hashes can require
  a very large circuit.
- `--nano-packed` uses the same admission, scanner and symbolic control
  compiler. The [packed backend](../Symbolic/Packed.lean) evaluates branch
  predicates and uses Nano operations on concrete words between
  instructions. [Packed](Packed.lean) proves `Packed.verify_eq` against
  the scalar evaluator. This mode supports the full signed examples.

[ActiveChecks](ActiveChecks.lean) compares both paths with explicit
receipts, including an assigned selector followed by failing `VERIFY`
and an unassigned selector that exits through a success marker.

The older [Verifier](Verifier.lean) and [Evaluation](Evaluation.lean)
describe a separate shape-specific program for the historical grammar
and 4HALF transport.
