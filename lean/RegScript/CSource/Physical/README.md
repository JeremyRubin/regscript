# Physical verifier state

[↑ CSource](../README.md)

The [resident and scheduled entries](../Public/Active.lean) use the
native C driver for active programs. For decoded programs up to 4,000,000
bytes, [`PhysicalBody.runNative_eq`](ActiveNative.lean) proves receipt
agreement with the active interpreter given available workspace and the
specified host services. `activeReport_eq` proves that the driver returns
a defined report even on rejection. A missing transition would fail this
stronger statement.

## Structural scan

[ActiveReader](ActiveReader.lean) reads extension operands with the C
cursor and delegates other instructions to the existing header reader.
[ActivePreflight](ActivePreflight.lean) connects the native scanner and
its measured routine depths to each checked byte range. A marker in a
routine or in either arm of a branch ends preflight before allocation.

[`ActiveWalk.Diagnostic.scan_eq`](ActiveDiagnostic.lean) compares the
three diagnostic outcomes with `ReleaseHost.scan`. The diagnostic uses
the maximum 32-bit balance for the directory debit, reuses completed
routines at adjacent identical starts, and preserves the difference
between malformed bytes, a success marker and ordinary completion.
A complete scan alone says nothing about payment or execution success.

## Execution

[Body](Body.lean) owns the directory debit, workspace allocation,
release and clean-stream check. [ActiveHeader](ActiveHeader.lean)
connects the active C reader to the execution header at each live cursor.
[ActiveWalk](ActiveWalk.lean) proves the native stack transitions for
main, direct calls and batch records, including inherited frame depths,
repeat ordinals and the reserved cursor slots.

[ActiveRun](ActiveRun.lean) gives the recursive byte traversal used in the
proof. Each iteration rereads its loop body. Direct and batched calls
select the original routine span by ID, including aliases.
[ActiveScan](ActiveScan.lean) proves agreement between the C reader and
the interpreter on these bounded ranges. [ActiveEngine](ActiveEngine.lean)
projects the physical bank arena, native tick balance and instruction
effects to the active interpreter.

- [ActiveChain](ActiveChain.lean) resolves the state and digit before
  prefix reads. [ChainTail](ChainTail.lean) handles debit, zero rounds
  and digest calls.
- [ActiveVectors](ActiveVectors.lean) proves the packed header decoder
  and runs JOIN and SHA256STREAM over the physical segment reader.
- [ActiveBank](ActiveBank.lean), [ActiveTrim](ActiveTrim.lean) and
  [ActivePath](ActivePath.lean) prove ring updates and the contiguous
  LOADPATH copy.
