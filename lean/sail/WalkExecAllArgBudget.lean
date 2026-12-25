import WalkExecAllArgProgress
import WalkExecAllArguments
import WalkExecAllCounters

/-! Recover the whole argument debit from the total of the two budget
  words. The total and dispatch count wrap, but remaining never grows. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

open ReleaseBatch Verifier BatchId CSource.Charge

variable {e : Main} {v : Registers} {m a z : RAM} {base work next : Work}
  {calls : UInt32} {st final : State} {ticks : Nat} {b : UInt8}

theorem unitTotal (work : Work) :
    (Batch.unitCost work).spent + (Batch.unitCost work).remaining = work.spent + work.remaining := by
  change work.spent+1+(work.remaining-1) = _
  rw [UInt32.add_assoc, UInt32.add_comm 1, UInt32.sub_add_cancel]

private theorem debitTotal
    (total : next.spent + next.remaining = work.spent + work.remaining)
    (balance : st.remaining = work.remaining.toNat)
    (left : final.remaining = next.remaining.toNat)
    (less : final.remaining ≤ st.remaining) :
    next = bodyCost work (st.remaining-final.remaining) := by
  let cost := st.remaining-final.remaining
  have enough : cost ≤ work.remaining.toNat := by unfold cost; omega
  have remaining : next.remaining = (bodyCost work cost).remaining := by
    apply UInt32.toNat_inj.mp
    rw [bodyCost.remaining enough]
    unfold cost
    omega
  have spent : next.spent = (bodyCost work cost).spent := by
    apply (UInt32.add_left_inj next.remaining).mp
    rw [total, remaining]
    change _ = work.spent+cost.toUInt32+(work.remaining-cost.toUInt32)
    rw [UInt32.add_assoc, UInt32.add_comm cost.toUInt32, UInt32.sub_add_cancel]
  change Work.mk next.spent next.remaining = bodyCost work cost
  rw [spent, remaining]

theorem argumentsBudget
    (old : ResultWords v m base st a)
    (bound : st.remaining ≤ base.remaining.toNat)
    (balance : st.remaining = work.remaining.toNat)
    (entry : ExecBudget v a work calls)
    (total : next.spent + next.remaining = work.spent + work.remaining)
    (left : final.remaining = next.remaining.toNat)
    (less : final.remaining ≤ st.remaining)
    (dispatch : final.dispatched = st.dispatched+ticks)
    (hashCalls : final.hashCalls = st.hashCalls) (hashBlocks : final.hashBlocks = st.hashBlocks)
    (after : ExecBudget v z next (calls+ticks.toUInt32))
    (kept : ∀ i, v 10+28 ≤ i → i < v 10+36 → z i = a i) :
    ResultWords v m base final z := by
  rw [debitTotal total balance left less] at after
  have paid := old.charged bound balance (Nat.sub_le _ _) entry after kept
  have sub : st.remaining - (st.remaining-final.remaining) = final.remaining := by omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [← sub]; exact paid.spent
  · rw [← sub]; exact paid.remaining
  · rw [dispatch]; exact paid.dispatched
  · rw [hashCalls]; exact paid.hashCalls
  rw [hashBlocks]; exact paid.hashBlocks

theorem ArgProgress.firstBudget
    (progress : ArgProgress (recordState (dispatchState st) b) final)
    (old : ResultWords v m base st a)
    (bound : st.remaining ≤ base.remaining.toNat)
    (balance : st.remaining = work.remaining.toNat)
    (entry : ExecBudget v a work calls)
    (total : next.spent + next.remaining =
      (if b = 0x5d then Batch.unitCost (Batch.unitCost work) else Batch.unitCost work).spent +
      (if b = 0x5d then Batch.unitCost (Batch.unitCost work) else Batch.unitCost work).remaining)
    (left : final.remaining = next.remaining.toNat)
    (after : ExecBudget v z next (if b = 0x5d then calls+1+1 else calls+1))
    (kept : ∀ i, v 10+28 ≤ i → i < v 10+36 → z i = a i) :
    ResultWords v m base final z := by
  have less : final.remaining ≤ st.remaining := by
    apply Nat.le_trans progress.remaining
    unfold recordState dispatchState
    split <;> simp <;> omega
  by_cases batch : b = 0x5d
  · rw [if_pos batch, unitTotal, unitTotal] at total
    rw [if_pos batch, UInt32.add_assoc] at after
    rw [recordState, if_pos batch] at progress
    exact argumentsBudget (ticks := 2) old bound balance entry total left less
      progress.dispatched progress.hashCalls progress.hashBlocks after kept
  rw [if_neg batch, unitTotal] at total
  rw [if_neg batch] at after
  rw [recordState, if_neg batch] at progress
  exact argumentsBudget (ticks := 1) old bound balance entry total left less
    progress.dispatched progress.hashCalls progress.hashBlocks after kept

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
