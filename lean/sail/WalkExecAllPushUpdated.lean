import WalkExecAllPushProtected
import WalkExecPushBounds

/-! The protected slot copy cannot touch the descriptor table. Only
  the final count increment changes the writable-row invariant. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open SourceOp

variable {e : Main} {lengths storage first ptr : Nat} {u : Registers} {m : RAM}
  {bank : ReleaseMachine.Bank} {b : ReleaseDirectory.Bank}
  {banks : List ReleaseMachine.Bank} {xs : List UInt8}

theorem PushProtected.copiedRows {i dest len : Nat}
    (safe : PushProtected e lengths i dest len b) (sp : e.v 2-writerDepth ≤ u 2 ∧ u 2 ≤ e.v 2)
    (room : execStackDepth ≤ e.v 2) :
    ∀ k, e.v 2+8184 ≤ k → k < e.v 2+9720 →
      PushOp.copied (PushOp.saved u m) b lengths i dest ptr len k = m k := by
  intro k lo hi
  exact (PushOp.copied.keep (safe.stack k (by omega) (by omega))).trans
    (PushOp.saved.keep (by omega) (by omega))

theorem PushProtected.pushRows
    (safe : PushProtected e lengths (Deque.index first bank.values.length b.capacity)
      (slotPtr storage b (Deque.index first bank.values.length b.capacity)) xs.length b)
    (rows : PushRows e.domain e.v m e.workspace lengths storage e.dir (bank::banks))
    (data : PushOp.Bank e.domain m (poolBase e.v) lengths storage bank b first)
    (decl : (residentBanks e.dir.banks)[0]? = some b)
    (pass : PushOp.Permitted bank xs) (sp : e.v 2-writerDepth ≤ u 2 ∧ u 2 ≤ e.v 2) (room : execStackDepth ≤ e.v 2) :
    PushRows e.domain e.v (PushOp.written u m (poolBase e.v) lengths storage ptr xs bank b first)
      e.workspace lengths storage e.dir ({bank with values := bank.values ++ [xs]}::banks) :=
  rows.push data decl (data.capacity ▸ pass.1) (safe.copiedRows sp room)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
