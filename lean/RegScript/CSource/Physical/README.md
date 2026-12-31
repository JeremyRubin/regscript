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
[ActiveRun](ActiveRun.lean) uses the parsed control tree and call stack,
the physical bank arena and the native tick balance. [ActiveEngine](ActiveEngine.lean)
projects its instruction effects to the active interpreter.

- [ActiveChain](ActiveChain.lean) resolves the state and digit before
  prefix reads. [ChainTail](ChainTail.lean) handles debit, zero rounds
  and digest calls.
- [ActiveVectors](ActiveVectors.lean) proves the packed header decoder
  and runs JOIN and SHA256STREAM over the physical segment reader.
- [ActiveBank](ActiveBank.lean), [ActiveTrim](ActiveTrim.lean) and
  [ActivePath](ActivePath.lean) prove ring updates and the contiguous
  LOADPATH copy.

[Body](Body.lean) contains the separate byte-walker model. Its execution
proof covers the earlier framing rules. The active receipt proof uses
the parsed control tree and shares the physical [effects](Effects.lean).
