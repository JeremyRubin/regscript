import WalkLoopResident

/-! Keep the reader, stack and billing words in agreement between
  the entry debit, operand reads, body charge and frame push. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Native.Execute CSource.Charge

structure Counters (v : Registers) (m : RAM) (work : Work) (calls : UInt32) : Prop where
  spent : readLE m 4 (v 10+16) = work.spent.toNat
  remaining : readLE m 4 (v 10+20) = work.remaining.toNat
  calls : readLE m 4 (v 10+24) = calls.toNat

variable {domain : Nat → Prop} {v : Registers} {pc p len n j : Nat} {fs : List Saved}
  {ids : List Nat} {m a : RAM} {x : Prefix} {ord : UInt8} {work next : Work}
  {calls : UInt32} {bs : List UInt8} {b : UInt8}

theorem Counters.keep (h : Counters v m work calls)
    (same : ∀ i, v 10+16 ≤ i → i < v 10+28 → a i = m i) : Counters v a work calls := by
  refine ⟨(read_same _ _ ?_).trans h.spent, (read_same _ _ ?_).trans h.remaining,
    (read_same _ _ ?_).trans h.calls⟩
  all_goals exact fun i lo hi => same i (by omega) (by omega)

theorem Counters.meter (h : Counters v a next calls)
    {old : UInt32} (mapped : Meter domain v m work old) (nz : work.remaining.toNat ≠ 0) :
    Meter domain v a next calls :=
  ⟨mapped.room, mapped.balance, h.remaining, fun _ =>
    ⟨(mapped.funded nz).1, (mapped.funded nz).2.1, h.spent, h.calls⟩⟩

theorem Counters.paid (h : Counters v m work calls) (next : Work) :
    Counters v (receipt v m next) next calls := by
  unfold receipt
  constructor
  · rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ next.spent.toNat_lt
  · exact read_store _ _ _ _ next.remaining.toNat_lt
  rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega)]
  exact h.calls

theorem Counters.push (h : Counters v m work calls)
    (sep : Separate v p len) (small : n < 36) (limited : j < 4) :
    Counters v (loopPushRAM v len n j x ord m) work calls := by
  have := sep.state
  exact h.keep fun i lo hi => loopPushRAM.outside small limited i (by omega) (by omega)

theorem Counters.read (h : Counters v m work calls)
    (caller : Caller domain v pc p len) (sep : Separate v p len) :
    Counters v (loopRAM v len bs m) work calls := by
  have := sep.stack
  have := sep.state
  have := caller.top
  apply h.keep
  intro i lo hi
  rw [loopRAM, localByte.outside i (by omega) (by omega), localByte.outside i (by omega) (by omega)]

theorem ExecStack.consumed (fields : ExecStack v m fs ids) (caller : Caller domain v pc p len)
    (stack : Stack domain v) (machine : Ordinals v)
    (small : fs.length ≤ 36) (limited : ids.length ≤ 4) :
    ExecStack v (WalkBatch.consumed v len b bs m) fs ids := by
  apply fields.keep small limited
  intro i region
  rcases region with state | rfl
  · exact WalkBatch.consumed.outside caller stack i state.1 state.2
  have := machine.state
  have := machine.stack
  have := caller.top
  rw [WalkBatch.consumed, OperandReader.advance, store_outside _ _ _ _ _ (by omega)]
  apply Spill.untouched_byte
  intro z mem
  have := spills z mem
  omega

theorem ExecStack.read (fields : ExecStack v m fs ids) (caller : Caller domain v pc p len)
    (stack : Stack domain v) (machine : Ordinals v)
    (small : fs.length ≤ 36) (limited : ids.length ≤ 4) :
    ExecStack v (loopRAM v len bs m) fs ids := by
  apply fields.keep small limited
  intro i region
  rcases region with state | rfl
  · exact loopRAM.outside caller stack i state.1 state.2
  have := machine.state
  have := machine.stack
  have := caller.top
  rw [loopRAM, localByte.outside _ (by omega) (by omega), localByte.outside _ (by omega) (by omega)]

theorem ExecStack.debit (fields : ExecStack v m fs ids) (sep : Separate v p len)
    (small : fs.length ≤ 36) (limited : ids.length ≤ 4) :
    ExecStack v (Batch.update v m work calls) fs ids := by
  have := sep.state
  exact fields.keep small limited fun i region => Batch.update_outside _ _ _ _ _ (by omega)

theorem ExecStack.body (fields : ExecStack v m fs ids) (sep : Separate v p len)
    (small : fs.length ≤ 36) (limited : ids.length ≤ 4) :
    ExecStack v (receipt v m work) fs ids := by
  have := sep.state
  exact fields.keep small limited fun i region => receipt_outside _ _ _ _ (by omega)

theorem debit_input (input : OperandReader (v 12) p len m bs) (sep : Separate v p len) :
    OperandReader (v 12) p len (Batch.update v m work calls) bs := by
  have := sep.state
  have := sep.bytes
  exact input.keep fun i region => Batch.update_outside _ _ _ _ _ (by omega)

theorem unit_remaining (nz : work.remaining.toNat ≠ 0) :
    (Batch.unitCost work).remaining.toNat = work.remaining.toNat-1 := by
  have le : (1 : UInt32) ≤ work.remaining := by
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_one]; omega
  exact UInt32.toNat_sub_of_le _ _ le

theorem loop_accounting (nz : work.remaining.toNat ≠ 0) {k : Nat}
    (enough : k ≤ work.remaining.toNat-1) :
    let final := bodyCost (Batch.unitCost work) k
    final.remaining.toNat = work.remaining.toNat-1-k ∧
      final.spent = work.spent + (work.remaining.toNat-final.remaining.toNat).toUInt32 := by
  have := work.remaining.toNat_lt
  have cast : k.toUInt32.toNat = k := UInt32.toNat_ofNat_of_lt' (by change k < 2^32; omega)
  have le : k.toUInt32 ≤ (Batch.unitCost work).remaining := by
    rwa [UInt32.le_iff_toNat_le, cast, unit_remaining nz]
  have eq : (bodyCost (Batch.unitCost work) k).remaining.toNat = work.remaining.toNat-1-k := by
    unfold bodyCost
    simp only [UInt32.toNat_sub_of_le _ _ le, unit_remaining nz, cast]
  refine ⟨eq, ?_⟩
  rw [eq, show work.remaining.toNat-(work.remaining.toNat-1-k) = 1+k by omega]
  change work.spent+1+k.toUInt32 = work.spent+(1+k).toUInt32
  rw [UInt32.add_assoc]
  exact congrArg (work.spent + ·) (UInt32.ofNat_add 1 k).symm

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
