import WalkExecAllSliceEntry
import ExecSliceProgram
import WalkExecAllWritePrepare

/-! The writer may borrow from the original program or the slice stack.
  The slice body changes only its own frame before calling the writer. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor ptr fuel pc off start : Nat}
  {b kind : UInt8} {f : ReleaseSliceFields.Fields} {form : ReleaseSliceFields.Form}
  {work : Work} {calls : UInt32} {args raw rest xs : Bytes}
  {policy byte operand source writer cell product slice bank take reader : Nat}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

def SliceOutput (e : Main) (t : Registers) (pc slice writer : Nat) (m : RAM)
    (value : Option Bytes) (s : Cpu) : Prop :=
  ∃ a, (∀ i, i < SliceOp.base t ∨ t 2 ≤ i → a i = m i) ∧
    match value with
    | none => PolicyOp.Answer e.text e.domain s t pc a false
    | some xs => ∃ u p, SliceOp.Write e.text e.domain s t u pc writer (slice+227) a p xs ∧
        WriterSource e u p xs

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
