import WalkExecAllPushReject

/-! Regions protected from a new slot and its optional length word.
  The bank descriptor count and the spill frame are accounted for
  separately by the linked writer. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open PushOp

structure PushProtected (e : Main) (lengths i dest len : Nat) (b : ReleaseDirectory.Bank) : Prop where
  stack : ∀ k, e.v 2-execStackDepth ≤ k → k < e.v 2+22576 → PushOp.Outside b lengths i dest len k
  machine : ∀ k, e.v 10 ≤ k → k < e.v 10+360 → PushOp.Outside b lengths i dest len k
  wire : ∀ k, e.caller 11 ≤ k → k < e.caller 11+e.program.length → PushOp.Outside b lengths i dest len k
  rom : ∀ k, e.addr ≤ k → k < e.addr+e.bytes.length → PushOp.Outside b lengths i dest len k
  regs : ∀ k, (e.workspace+2016 ≤ k ∧ k < e.workspace+2046) ∨
    (e.workspace+4056 ≤ k ∧ k < e.workspace+4060) ∨
    (e.workspace+4080 ≤ k ∧ k < e.workspace+4080+15*e.width) → PushOp.Outside b lengths i dest len k
  caller : ∀ a z : RAM, (∀ k, PushOp.Outside b lengths i dest len k → z k = a k) →
    CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) a z

theorem PushProtected.target {e : Main} {lengths i dest len : Nat} {b : ReleaseDirectory.Bank}
    {u : Registers} (safe : PushProtected e lengths i dest len b)
    (sp : e.v 2-writerDepth ≤ u 2 ∧ u 2 ≤ e.v 2)
    (headerRoom : PushOp.fixedWidth lengths b ≠ 1 → PushOp.header lengths i dest+2 < 2^64)
    (room : SourceOp.payloadPtr b lengths dest+len ≤ 2^64)
    (mapped : Mapped e.domain len (SourceOp.payloadPtr b lengths dest)) :
    Target e.domain u (poolBase e.v) lengths i dest len b := by
  refine ⟨headerRoom, room, mapped, ?_, ?_⟩
  · intro k lo hi
    unfold PushOp.base at lo
    exact safe.stack k (by omega) (by omega)
  intro k lo hi
  unfold poolBase at lo hi
  exact safe.stack k (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
