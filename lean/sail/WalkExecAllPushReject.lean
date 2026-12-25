import WalkExecAllPushEntry
import PushRun
import WalkExecAllWriteCall

/-! A rejected append returns through the active writer continuation.
  Only the spill frame can change before the failure path. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage pos cursor : Nat} {st : State} {k : Scope}
  {s : Cpu} {a m z r : RAM} {w u : Registers} {work : Work} {calls : UInt32}
  {policy pc take reader : Nat} {l : BatchId.Site} {wire : Bytes} {op : UInt8}

theorem Paid.rejectPush {start : Cpu}
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos op wire
      st start a z work calls cursor w)
    (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (writes : RangeWrites e.v m a)
    (sp : e.v 2-writerDepth ≤ u 2 ∧ u 2+40 ≤ e.v 2)
    (resume : WriteReturn e u m pc)
    (result : Batch.CallResult e.text e.domain s u pc r false)
    (keep : ∀ i, i < PushOp.base u ∨ u 2 ≤ i → r i = m i) :
    e.result none s := by
  have status := resume result (fun i live => keep i (by omega)) (fun i lo _ => keep i (.inr lo))
  have failure := status.failed code.finish.status code.finish.image (by decide) (by decide)
  have spills : StoreWrites e.v e.workspace e.width r m := by
    intro i away _ _ _ _ _
    exact keep i (by unfold PushOp.base; omega)
  exact ⟨_, failure.free code.finish.status code.finish.exit code.finish.image,
    paid.before.kept.store (spills.trans writes.store), by simp⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
