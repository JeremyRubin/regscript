import WalkExecResultMetered

/-! Advance the receipt from any funded instruction boundary. The spent
  and dispatch words can wrap even when the remaining budget cannot. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId Verifier CSource.Charge

variable {v : Registers} {m a z : RAM} {base work : Work} {calls : UInt32}
  {st : ReleaseMachine.State} {cost ticks : Nat}

theorem ResultWords.charged (old : ResultWords v m base st a)
    (bound : st.remaining ≤ base.remaining.toNat)
    (balance : st.remaining = work.remaining.toNat) (funded : cost ≤ st.remaining)
    (entryBudget : ExecBudget v a work calls)
    (after : ExecBudget v z (bodyCost work cost) (calls+ticks.toUInt32))
    (kept : ∀ i, v 10+28 ≤ i → i < v 10+36 → z i = a i) :
    ResultWords v m base
      {st with remaining := st.remaining-cost, dispatched := st.dispatched+ticks} z := by
  have spent : work.spent = base.spent+(base.remaining.toNat-st.remaining).toUInt32 :=
    UInt32.toNat_inj.mp (entryBudget.spent.symm.trans old.spent)
  have number : calls = (readLE m 4 (v 10+24)).toUInt32 + st.dispatched.toUInt32 :=
    UInt32.toNat_inj.mp (entryBudget.dispatched.symm.trans old.dispatched)
  have same (n : Nat) (lo : 28 ≤ n) (hi : n ≤ 32) :
      readLE z 4 (v 10+n) = readLE a 4 (v 10+n) :=
    read_same _ _ (fun i l h => kept i (by omega) (by omega))
  refine ⟨?_, ?_, ?_, (same 28 (by decide) (by decide)).trans old.hashCalls,
    (same 32 (by decide) (by decide)).trans old.hashBlocks⟩
  · change _ = (base.spent+(base.remaining.toNat-(st.remaining-cost)).toUInt32).toNat
    rw [after.spent, show base.remaining.toNat-(st.remaining-cost) =
        base.remaining.toNat-st.remaining+cost by omega,
      show (base.remaining.toNat-st.remaining+cost).toUInt32 =
        (base.remaining.toNat-st.remaining).toUInt32 + cost.toUInt32 from UInt32.ofNat_add _ _,
      ← UInt32.add_assoc, ← spent]
    rfl
  · change _ = st.remaining-cost
    rw [after.balance, bodyCost.remaining (by omega), balance]
  change _ = addCounter m (v 10+24) (st.dispatched+ticks)
  rw [after.dispatched, number, addCounter, show (st.dispatched+ticks).toUInt32 =
    st.dispatched.toUInt32 + ticks.toUInt32 from UInt32.ofNat_add _ _, UInt32.add_assoc]

theorem RangeWrites.hash {domain : Nat → Prop} {caller : Registers} {pc : Nat}
    (writes : RangeWrites v z a) (entry : DequeCaller domain v caller pc) :
    ∀ i, v 10+28 ≤ i → i < v 10+36 → z i = a i := by
  have := entry.top
  have := entry.high
  have := entry.machine
  exact fun i lo hi => writes i (by omega) (by omega) (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
