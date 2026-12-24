import WalkExecRejectRange
import WalkExecMeteredReplay

/-! Preserve the exact source function while replaying a funded
  prefix. Split the interpreter fold at the failing visit. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open ReleaseBatch

variable {program stream bs : Bytes} {work : CSource.Charge.Work}
  {dir : ReleaseControl.Directory} {x : Prefix} {b arg : UInt8}
  {st : ReleaseMachine.State} {depth cost ticks rest more pos fuel : Nat}
  {e : ReleaseControl.Effects ReleaseMachine.State}
  {call : ReleaseControl.Invoke ReleaseMachine.State}
  {answers : UInt8 → Option Nat → Option Bool}

structure ExactState (answers : UInt8 → Option Nat → Option Bool)
    (st : ReleaseMachine.State) : Prop where
  clean : st.code = []
  exactReads : testSource st.registers st.banks = answers

theorem ExactState.metered (data : ExactState answers st) : MeteredState answers st :=
  ⟨data.clean, fun selected => by rw [data.exactReads]; exact selected⟩

theorem meteredCost.reject (data : ExactState answers st)
    {run : ReleaseMachine.State → Option ReleaseMachine.State}
    (later : ∀ u, ExactState answers u → run u = none) :
    (meteredCost cost ticks st).bind run = none := by
  unfold meteredCost
  split
  · exact later _ ⟨data.clean, data.exactReads⟩
  rfl

theorem rejectFold {fees dispatches : Nat → Nat} {bad last : Nat}
    (bound : bad ≤ last) (data : ExactState answers st)
    {body : ReleaseMachine.State → Nat → Option ReleaseMachine.State}
    (each : ∀ u ord, ord < bad → MeteredState answers u →
      body u ord = meteredCost (fees ord) (dispatches ord) u)
    (stop : ∀ u, ExactState answers u → body u bad = none) :
    (List.range (last+1)).foldlM body st = none := by
  rw [show last+1 = bad+(last-bad+1) by omega, List.range_add, List.foldlM_append,
    meteredCost.fold (fees := fees) (dispatches := dispatches) _ data.metered
      (fun u ord mem => each u ord (List.mem_range.mp mem))]
  apply meteredCost.reject data
  intro u h
  rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.foldlM_cons, stop u h]
  rfl

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
