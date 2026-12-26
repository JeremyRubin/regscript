import ExecHashCounters
import WalkExecAllCounters

/-! The hash handlers load the two activity counters with LW and
  store them separately with SW. The stored words wrap independently.
  A chain records its full round count only after the callback or
  digest loop returns successfully. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Verifier CSource.Charge

variable {v : Registers} {m a : RAM} {base work : Work} {calls : UInt32}
  {st : ReleaseMachine.State} {p n : Nat}

theorem ExecBudget.hashed (budget : ExecBudget v m work calls) (n b : Nat) :
    ExecBudget v (hashReceipt v m n b) work calls :=
  ⟨(hashReceipt.read _ _ _ _ _ _ (by omega)).trans budget.spent,
    (hashReceipt.read _ _ _ _ _ _ (by omega)).trans budget.balance,
    (hashReceipt.read _ _ _ _ _ _ (by omega)).trans budget.dispatched,
    (hashReceipt.read _ _ _ _ _ _ (by omega)).trans budget.pool⟩

theorem ResultWords.hashed (old : ResultWords v m base st a) (n b : Nat) :
    ResultWords v m base
      {st with hashCalls := st.hashCalls+n, hashBlocks := st.hashBlocks+b}
      (hashReceipt v a n b) := by
  obtain ⟨count, blocks⟩ := hashReceipt.values v a n b
  exact ⟨(hashReceipt.read _ _ _ _ _ _ (by omega)).trans old.spent,
    (hashReceipt.read _ _ _ _ _ _ (by omega)).trans old.remaining,
    (hashReceipt.read _ _ _ _ _ _ (by omega)).trans old.dispatched,
    count.trans (addCounter.accumulate old.hashCalls n),
    blocks.trans (addCounter.accumulate old.hashBlocks b)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
