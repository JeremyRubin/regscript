# Physical verifier state

[↑ CSource](../README.md)

[ActiveScan](ActiveScan.lean) proves that preflight and execution agree
with the active interpreter on programs up to 4,000,000 bytes.
`activePreflight_eq` compares malformed programs, success markers and
ordinary code before any instruction runs. `PhysicalBody.active_eq`
compares receipts assuming available workspace and the specified host
services.

[ActiveReader](ActiveReader.lean) reads extension operands with the C
cursor and delegates other instructions to the existing header reader.
[ActiveRun](ActiveRun.lean) rereads the selected byte ranges using
[ReleaseReplay.range](../../ReleaseReplay.lean). Each iteration rereads its
loop body. Direct and batched calls select the original routine span by
ID, including aliases. The preflight summary supplies the depth check.
[ActiveEngine](ActiveEngine.lean) projects the physical bank arena, native
tick balance and instruction effects to the active interpreter.

- [ActiveChain](ActiveChain.lean) resolves the state and digit before
  prefix reads. [ChainTail](ChainTail.lean) handles debit, zero rounds
  and digest calls.
- [ActiveVectors](ActiveVectors.lean) proves the packed header decoder
  and runs JOIN and SHA256STREAM over the physical segment reader.
- [ActiveBank](ActiveBank.lean), [ActiveTrim](ActiveTrim.lean) and
  [ActivePath](ActivePath.lean) prove ring updates and the contiguous
  LOADPATH copy.

[Body](Body.lean) models the native driver stack for the earlier framing
rules. The active receipt proof uses recursive byte traversal and the
same physical [effects](Effects.lean). It leaves the correspondence to
the native driver's individual stack transitions open.
