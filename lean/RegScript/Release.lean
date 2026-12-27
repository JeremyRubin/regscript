import RegScript.Nano.Values.ReductionFold
import RegScript.ReleaseReduction
import RegScript.ReleaseCalls
import RegScript.ReleaseDigitFields
import RegScript.ReleaseEqualFields
import RegScript.Packed
import RegScript.CSource.Clang.Release
import RegScript.CSource.Clang.Access
import RegScript.CSource.Value.ConstantTags
import RegScript.CSource.Walk.ProgramReader
import RegScript.CSource.Walk.ReaderBounds
import RegScript.CSource.Memory.Defined
import RegScript.CSource.Batch.Defined
import RegScript.CSource.Physical.ReadDefined
import RegScript.CSource.Physical.StoreDefined
import RegScript.CSource.Physical.BankDefined
import RegScript.BaseModeProof
import RegScript.Verifier.Source.Walk
import RegScript.CSource.Public.Release
import RegScript.CSource.Public.Defined
import RegScript.CSource.Public.Transaction
import RegScript.CSource.Public.Settlement
import RegScript.Verifier.Source.Debug
import RegScript.Verifier.Source.Hash
import RegScript.Verifier.Source.Batch
import RegScript.Verifier.Source.Policy
import RegScript.Verifier.Source.Value
import RegScript.Verifier.Source.Stack
import RegScript.Nano.Mounted.ProductPlan
import RegScript.CSource.Header.Effects
import RegScript.Nano.Control.ControlProgram
import RegScript.Nano.Raw.Evaluation
import RegScript.Nano.Scan.Evaluation
import RegScript.Nano.Program.Receipt
import RegScript.Nano.Address
import RegScript.Nano.BaseXor
import RegScript.WordEncoding
import RegScript.Header
import RegScript.ReaderBounds
import RegScript.RVProofs
import RegScript.Admission
import RegScript.PooledEntry
import RegScript.CSourceCompute
import RegScript.Deque
import RegScript.RoutineDepth
import RegScript.ZstdABI
import RegScript.Zstd.Sequence.Blocks
import RegScript.Zstd.Sequence.Wire
import RegScript.Zstd.Sequence.Coded
import RegScript.Zstd.Prefix.Size
import RegScript.Zstd.Header.Table
import RegScript.Zstd.Build.Defaults
import RegScript.GoodDecode
import RegScript.PageSchedule
import RegScript.ReleaseHost
import RegScript.ScheduledProofs

import RegScript.BankArena
import RegScript.BankRemoval
import RegScript.CSourceReleaseBody
import RegScript.CSource.Batch.Execution
import RegScript.ReleaseSpend
import RegScript.FourHNativeDecode
import RegScript.FourHNativeSymbolBounds
import RegScript.CSource.Batch.Footprint
import RegScript.CSourceReleaseAccounting

/-! Release source-linked verifier, pooled accounting and compact Zstd
decoding. Also builds the historical 4HALF proofs used by Nano. -/

namespace RegScript.CSource.Clang.Release
open RestrictedC

/-- On the release LP64 targets size_t is unsigned long. The decoder
must agree with the verifier about whether uint64_t is the same type. -/
theorem shared_layout :
    Zstd.Recovery.layout.val =
      match layout.val with
      | .ulong => SizeType.word
      | .ullong => SizeType.other := rfl

open Lean in
run_cmd do
  for ax in ← collectAxioms ``shared_layout do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in release ABI agreement"

end RegScript.CSource.Clang.Release
