import WalkExecAllPushEntry
import PushRun
import WalkExecAllWriteState

/-! A rejected append changes only its spill frame. Even if an earlier
  destination succeeded, the caller's protected bytes are intact. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage pos cursor pc : Nat} {st : State} {k : Scope}
  {s : Cpu} {m r : RAM} {u : Registers} {work : Work} {calls : UInt32} {rest : Bytes}

theorem WriteState.rejectPush
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (sp : e.v 2-writerDepth ≤ u 2 ∧ u 2+40 ≤ e.v 2)
    (result : Batch.CallResult e.text e.domain s u pc r false)
    (keep : ∀ i, i < PushOp.base u ∨ u 2 ≤ i → r i = m i) :
    WriteOutcome e lengths storage k pos rest work calls cursor u pc m none s := by
  have spills : StoreWrites e.v e.workspace e.width r m := by
    intro i away _ _ _ _ _
    exact keep i (by unfold PushOp.base; omega)
  exact ⟨r, result, fun i live => keep i (by omega), fun i lo _ => keep i (.inr lo),
    ready.kept.store spills⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
