# Nano verifier

[↑ RegScript](../README.md)

Start with [Verifier](Verifier.lean) for the integrated `--nano` model.
`NanoBase.active_eq` relates its public receipt to `BaseMode.active` for
the same decoder, transaction, physical witness, authenticated paths and
tick allowance.

[Raw](Raw/README.md) covers the active `--nano-raw` gate evaluator and
the equivalent `--nano-packed` walk used for large signatures. For an
acceptance predicate over a witness stream, see [Symbolic/Spend](Symbolic/Spend.lean).
Check the build group before relying on an experimental module.

- [Admission](Admission/README.md) — Spend admission
- [Arithmetic](Arithmetic/README.md) — Arithmetic operations
- [Bank](Bank/README.md) — Bank transitions
- [Batch](Batch/README.md) — Batch records
- [Circuit](Circuit/README.md) — Circuit compilation
- [Control](Control/README.md) — Control tapes
- [Curve](Curve/README.md) — Curve operations
- [Directory](Directory/README.md) — Program directories
- [Encoding](Encoding/README.md) — Wire integers
- [FourH](FourH/README.md) — 4HALF decoding
- [Fresh](Fresh/README.md) — Initial storage
- [Hashing](Hashing/README.md) — Message hashing
- [Meter](Meter/README.md) — Execution charges
- [Mounted](Mounted/README.md) — Mounted execution
- [Operand](Operand/README.md) — Operand access
- [Ordinary](Ordinary/README.md) — Ordinary instructions
- [Original](Original/README.md) — Raw spends
- [Path](Path/README.md) — Path evaluation
- [Payload](Payload/README.md) — Payload access
- [Presented](Presented/README.md) — Presented execution
- [Program](Program/README.md) — Program representation
- [Raw](Raw/README.md) — Active scalar and packed receipts
- [Receipt](Receipt/README.md) — Receipt construction
- [Scan](Scan/README.md) — Program scanning
- [Segments](Segments/README.md) — Segment assembly
- [Signature](Signature/README.md) — Signature instructions
- [Site](Site/README.md) — Site cache
- [Stack](Stack/README.md) — Stack operations
- [Storage](Storage/README.md) — Store and cursors
- [Transaction](Transaction/README.md) — Transaction context
- [Values](Values/README.md) — Value operations
- [Walk](Walk/README.md) — Instruction handlers
