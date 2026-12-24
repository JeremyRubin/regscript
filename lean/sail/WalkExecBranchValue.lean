import WalkExecMeteredCost
import SourceRead

/-! Compute the release action of a framed IF for any selector.
  Missing sources and values rejected by branchTruth both fail. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v w caller : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {site pc addr start owner count reader : Nat}
  {program bs : List UInt8} {work : Work} {calls : UInt32}
  {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
  {x : BranchPrefix} {n len : Nat} {ord : UInt8}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {f : Suspended}
variable {l : Site} {sel : UInt8} {left right mid stop pos compact source : Nat}
  {yes : Bool} {rest body : List UInt8} {z : RAM}
variable {policy take workspace slots width lengths storage : Nat}
  {st : ReleaseMachine.State} {e : ReleaseControl.Effects ReleaseMachine.State}
  {invoke : ReleaseControl.Invoke ReleaseMachine.State} {dir : ReleaseControl.Directory}
  {definition : Option Nat}

def condition (st : ReleaseMachine.State) (ids : List Nat) (sel : UInt8) :=
  (SourceOp.value st.registers st.banks ids.head? sel).bind (ReleaseControl.branchTruth sel)

theorem MeteredEffects.sourceIf (model : MeteredEffects e)
    (ids : List Nat) (depth pos : Nat) (read : x.Read bs) :
    (ReleaseControl.frame dir definition ids.length 0x53 (sel::bs)).bind
        (ReleaseReplay.enter e invoke ids depth pos 0x53 st) =
      if st.remaining = 0 then none
      else (condition st ids sel).map fun yes =>
        .branch yes {st with remaining := st.remaining-1, dispatched := st.dispatched+1} := by
  rw [read.frame, Option.bind_some, ReleaseReplay.enter, model.debit, ReleaseMachine.debit]
  split
  · rw [if_neg (by omega)]
    simp [model.dispatch, model.source, SourceOp.value.release, condition, Option.map_eq_bind]
    cases SourceOp.value st.registers st.banks ids.head? sel <;> rfl
  rw [if_pos (by omega)]
  rfl

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
