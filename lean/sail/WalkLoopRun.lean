import WalkLoopBudget

/-! Compare the linked REPEAT return with the executable native
  single step. Project work, dispatches, ordinal flags and the live stack. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Native.Execute CSource.Charge

def ExecReply (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc : Nat) (work : Work) (calls : UInt32) :
    Option (VM.Machine ⊕ (State × VM.Machine)) → Prop
  | none => ∃ a, Invalid text domain s v pc a
  | some (.inl _) => False
  | some (.inr (next, vm)) =>
    ∃ a after, More text domain s v pc a ∧ Resident v a next ∧
      Counters v a after (calls+1) ∧ after.remaining.toNat = vm.work ∧
      after.spent = work.spent + (work.remaining.toNat-after.remaining.toNat).toUInt32 ∧
      readLE a 1 (v 10+72) = 0 ∧ readLE a 1 (v 10+73) = 1

variable {domain : Nat → Prop} {v : Registers} {pc p len start reader pos d addr : Nat}
  {m a : RAM} {text bytes : List Nat} {s : Cpu} {fs : List Saved} {ids : List Nat}
  {bs wire : List UInt8} {x : Prefix} {work : Work} {calls : UInt32} {st : VM.Machine}

private theorem LoopStep.accept (code : LoopStep text start reader)
    (caller : Caller domain v pc p len) (stack : Stack domain v) (machine : Ordinals v)
    (mapped : Mapped domain 1 (v 10+72)) (exec : v 11 = 0)
    (small : fs.length < 36) (limited : ids.length < 4) (fits : len < 2^32)
    (fields : ExecStack v m fs ids) (sep : Separate v p len)
    (available : st.work = work.remaining.toNat) (nz : work.remaining.toNat ≠ 0)
    (counters : Counters v m (Batch.unitCost work) (calls+1))
    (enough : VM.units x.width.toNat ≤ work.remaining.toNat-1)
    (accepted : Admitted text domain s start pc p len v x
      (receipt v m (bodyCost (Batch.unitCost work) (VM.units x.width.toNat)))) :
    ExecReply text domain s v pc work calls (some (.inr (x.enter len fs ids, x.pay st))) := by
  let final := bodyCost (Batch.unitCost work) (VM.units x.width.toNat)
  let out := receipt v m final
  have paid : ExecStack v out fs ids := fields.body sep (by omega) (by omega)
  let ord := out (v 10+72)
  have outer : readLE out 1 (v 10+72) = ord.toNat := by
    rw [readLE, readLE, Nat.mul_zero, Nat.add_zero]
  have ret := code.enter accepted caller stack machine small limited fits paid.depth paid.count
    mapped outer
  obtain ⟨_, _, body, _⟩ := accepted
  have stored := paid.enter exec machine small limited fits body.stop body.input.pos outer
  have eq := loop_accounting nz enough
  refine ⟨_, final, ret, stored, (counters.paid final).push sep small limited, ?_, eq.2,
    loopPushRAM.ordinal machine exec⟩
  rw [Prefix.pay]
  dsimp only
  rw [available]
  exact eq.1

private theorem LoopStep.priced (code : LoopStep text start reader)
    (caller : Caller domain v pc p len) (stack : Stack domain v) (machine : Ordinals v)
    (mapped : Mapped domain 1 (v 10+72)) (exec : v 11 = 0)
    (small : fs.length < 36) (limited : ids.length < 4) (fits : len < 2^32)
    (fields : ExecStack v m fs ids) (sep : Separate v p len)
    (available : st.work = work.remaining.toNat) (nz : work.remaining.toNat ≠ 0)
    (meter : Meter domain v a work calls) (counters : Counters v m (Batch.unitCost work) (calls+1))
    (parsed : ParsedLoop text domain s start pc p len v bs m) :
    ExecReply text domain s v pc work calls (repeatExecution len fs ids bs st) := by
  rw [repeatExecution, if_neg (by omega)]
  unfold ParsedLoop at parsed
  cases read : readLoop bs with
  | none =>
    rw [read] at parsed
    exact ⟨_, parsed⟩
  | some x =>
    rw [read] at parsed
    obtain ⟨_, _, body, hit⟩ := parsed
    have after := counters.read (bs := bs) caller sep
    have charged := code.fee.execute code.toLoopEntry hit body exec
      (fun _ => after.meter meter nz) sep .word64
    rw [charge, unit_remaining nz] at charged
    dsimp only
    rw [available]
    split
    · rename_i reject
      rw [if_pos reject] at charged
      exact ⟨_, charged.2⟩
    rename_i paid
    rw [if_neg paid] at charged
    exact code.accept caller stack machine mapped exec small limited fits
      (fields.read caller stack machine (by omega) (by omega)) sep available nz after
      (by omega) charged

theorem Headers.empty (headers : Headers text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (caller : Caller domain v pc p len)
    {b : UInt8} (input : OperandReader (v 12) p len m (b::bs)) (exec : v 11 = 0)
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (pointer : readLE (consumed v len b bs m) 8 (v 10+352) = d)
    (normal : Pending d b) (meter : Meter domain v (consumed v len b bs m) work calls)
    (zero : work.remaining.toNat = 0) :
    Invalid text domain s v pc (consumed v len b bs m) := by
  by_cases pool : d = 0
  · rw [pool] at pointer normal
    have result := headers.flat.run entry ram caller input bound field pointer (fun _ _ => meter)
    rw [FlatResult, if_neg (normal.1 rfl)] at result
    obtain ⟨_, _, _, hit⟩ := result
    rw [if_neg (show ¬ v 11 ≠ 0 from fun ne => ne exec), Charged, if_pos zero] at hit
    exact ⟨_, hit.2⟩
  have result := headers.toPacked.execute entry ram caller input bound field pointer pool exec meter
    (fun nz => False.elim (nz zero))
  rw [Executed, if_pos zero] at result
  exact ⟨_, result.2⟩

theorem execution_depth (fs : List Saved) : ifs fs + loops fs = fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    by_cases branch : f.visitsLeft = 0 <;> simp [ifs, loops, branch] at * <;> omega

private theorem LoopStep.funded (code : LoopStep text start reader)
    (hit : AtHandler text domain s start pc v (fetched v p len d 0x50 bs)
      (Batch.update v m (Batch.unitCost work) (calls+1)) (offset d 0x50))
    (caller : Caller domain v pc p len) (stack : Stack domain v) (machine : Ordinals v)
    (mapped : Mapped domain 1 (v 10+72)) (exec : v 11 = 0)
    (fits : len < 2^32) (depth : Native.Execute.ifs fs ≤ 32)
    (count : loops fs = ids.length) (limited : ids.length ≤ 4)
    (fields : ExecStack v m fs ids) (sep : Separate v p len)
    (available : st.work = work.remaining.toNat) (nz : work.remaining.toNat ≠ 0)
    (meter : Meter domain v m work calls) (input : OperandReader (v 12) p len m bs) :
    ExecReply text domain s v pc work calls (repeatExecution len fs ids bs st) := by
  have total := execution_depth fs
  have paid : ExecStack v (Batch.update v m (Batch.unitCost work) (calls+1)) fs ids :=
    fields.debit sep (by omega) limited
  have parse := code.read hit caller stack paid.count (debit_input input sep)
  by_cases full : 4 ≤ ids.length
  · rw [if_pos full] at parse
    rw [repeatExecution, if_pos (.inr full)]
    exact ⟨_, parse⟩
  rw [if_neg full] at parse
  have counters := Batch.update_values v m (Batch.unitCost work) (calls+1)
  exact code.priced caller stack machine mapped exec (by omega) (by omega) fits paid sep
    available nz meter ⟨counters.1, counters.2.1, counters.2.2⟩ parse

theorem LoopStep.execute (code : LoopStep text start reader)
    (headers : Headers text bytes addr start) (entry : Ready s v (ptr start))
    (ram : Covers s m domain) (caller : Caller domain v pc p len)
    (stack : Stack domain v) (machine : Ordinals v)
    (input : OperandReader (v 12) p len m (0x50::bs)) (exec : v 11 = 0)
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (pointer : readLE (consumed v len 0x50 bs m) 8 (v 10+352) = d)
    (table : d ≠ 0 → Link.Rodata domain addr bytes m ∧ Protected v)
    (mapped : Mapped domain 1 (v 10+72)) (fits : len < 2^32)
    (state : Resident v m ⟨pos, len, fs, ids⟩) (outer : readLE m 1 (v 10+72) = ids.headD 0)
    (depth : Native.Execute.ifs fs ≤ 32) (count : loops fs = ids.length) (limited : ids.length ≤ 4)
    (wireAt : Native.rangeBytes wire pos len = 0x50 :: bs)
    (meter : Meter domain v (consumed v len 0x50 bs m) work calls)
    (sep : Separate v p len) (safe : SeparateMeter v)
    (available : st.work = work.remaining.toNat) (ctx : VM.Context) :
    ExecReply text domain s v pc work calls (executionStep ctx wire (⟨pos, len, fs, ids⟩, st)) := by
  have cursor : len-(0x50 :: bs : List UInt8).length = pos := input.pos.symm.trans state.cursor
  rw [repeat_execution ctx st wireAt input.remaining cursor count]
  by_cases zero : work.remaining.toNat = 0
  · rw [repeatExecution, if_pos (.inl (available.trans zero))]
    exact ⟨_, headers.empty entry ram caller input exec bound field pointer
      (repeat_pending d) meter zero⟩
  have hit := headers.execute entry ram caller input bound field pointer exec (repeat_pending d)
    meter zero safe table
  have fields : ExecStack v m fs ids :=
    ⟨state.depth, state.loops, state.frames, state.ids, outer⟩
  have total := execution_depth fs
  exact code.funded hit.2 caller stack machine mapped exec fits depth count limited
    (fields.consumed caller stack machine (by omega) limited) sep available zero meter
    (caller.afterHeader input)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
