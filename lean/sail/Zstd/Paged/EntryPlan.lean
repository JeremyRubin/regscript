import Zstd.Paged.EntryFields
import Zstd.Paged.EntryReturn
import Zstd.Paged.EntryLoop

/-! The planner checks its table pointer before the capacity. A valid
    call sets each lifetime to the corresponding page index. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {text : List Nat} {s : Cpu} {m : RAM}
  {v w t : Registers} {pc : Nat}

private theorem planTail (op : Alu) (v : Registers) (sp : Nat) :
    let t := capRegs op (planRegs op v sp) 20 21
    (if t 13 < t 14 then Trace.tail (address (ZstdPC.plan+43)) t else .tail (address (ZstdPC.plan+19)) t) =
    (if biased op (op.plus (v 14) 0) < threshold op then Trace.tail (address (ZstdPC.plan+43)) t
      else .tail (address (ZstdPC.plan+19)) t) := rfl

private theorem planGate {n : Nat} (fit : n < 2^64) (r : Registers) (a : RAM) :
    Link.Reaches domain
      (if biased rv (rv.plus n 0) < threshold rv then .tail (address (ZstdPC.plan+43)) r
        else .tail (address (ZstdPC.plan+19)) r) a
      ⟨address (if 131072 < n ∧ n ≤ 4000000 then ZstdPC.plan+19 else ZstdPC.plan+43), r, a⟩ := by
  by_cases ok : 131072 < n ∧ n ≤ 4000000
  · rw [if_neg (Nat.not_lt_of_ge ((capTest fit).mpr ok)), if_pos ok]
    exact Link.Reaches.tail _ _ _ _
  rw [if_pos (Nat.lt_of_not_ge (mt (capTest fit).mp ok)), if_neg ok]
  exact Link.Reaches.tail _ _ _ _

private def savedPlan (v : Registers) := planRegs rv v (Mode.plan.stack v)
private def checkedPlan (v : Registers) := capRegs rv (savedPlan v) 20 21
private def planRequest (v : Registers) :=
  put (planClear rv (checkedPlan v)) 1 (address (ZstdPC.plan+27))

private theorem planArgs (h : Entry domain .plan v) (same : Restores (planRequest v) w)
    (fixed : ∀ i, i ≠ 8 → i ≠ 10 → t i = indexRegs rv w i) :
    Arguments .plan v (put (callRegs rv t 0 19 18 9) 1 (address (ZstdPC.plan+43))) := by
  have sp : t 2 = Mode.plan.stack v :=
    (fixed 2 (by decide) (by decide)).trans (same 2 (by decide) rfl)
  refine ⟨rfl, sp, ?_, ?_, ?_, ?_, ?_⟩
  · have work : t 19 = v 10 := (fixed 19 (by decide) (by decide)).trans
      ((same 19 (by decide) rfl).trans (Nat.mod_eq_of_lt (h.fits 10)))
    change rv.plus (t 19) 0 = _
    rw [work]
    exact Nat.mod_eq_of_lt (h.fits 10)
  · have body : t 18 = v 11 := (fixed 18 (by decide) (by decide)).trans
      ((same 18 (by decide) rfl).trans (Nat.mod_eq_of_lt (h.fits 11)))
    change rv.plus (t 18) 0 = _
    rw [body]
    exact Nat.mod_eq_of_lt (h.fits 11)
  · have count : t 9 = v 12 := (fixed 9 (by decide) (by decide)).trans
      ((same 9 (by decide) rfl).trans (Nat.mod_eq_of_lt (h.fits 12)))
    change rv.plus (t 9) 0 = _
    rw [count]
    exact Nat.mod_eq_of_lt (h.fits 12)
  · change rv.plus (t 2) 0 = _
    rw [sp]
    have := h.record.2
    have := h.fits 2
    exact Nat.mod_eq_of_lt (by omega : Mode.plan.output v < 2^64)
  intro i q ne free
  have other : i ≠ 1 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 ∧
      i ≠ 14 ∧ i ≠ 18 ∧ i ≠ 19 ∧ i ≠ 20 ∧ i ≠ 21 := by
    simp [Mode.slots,planSlots] at free; simp [volatile] at q; omega
  simp only [callRegs, put, other, ↓reduceIte]
  rw [fixed _ other.2.1 other.2.2.2.1]
  simp only [indexRegs, put, other, ↓reduceIte]
  rw [same _ other.1 q]
  simp only [planRequest, planClear, checkedPlan, capRegs, savedPlan, planRegs,
    put, ne, other, ↓reduceIte]

private theorem planAdmitted (code : PlanCode (loadLinked text 0) ZstdPC.plan) (image : Link.Image text)
    (h : Entry domain .plan v) (good : Mode.plan.Admit v) (table : Table domain v)
    (enter : Link.AtPC text domain s 19 (ZstdPC.plan+19) (checkedPlan v) (Mode.plan.saved v m)) :
    Link.ThroughFills text domain (EntryResult text domain .plan v m pc) s := by
  let sp := Mode.plan.stack v
  have top : sp+240 = v 2 := h.top
  have := h.fits 2
  have := good.1.2
  have init := enter.then_tail image (by decide) (code.prepare _ _)
  have jump : Link.AtPC text domain s 27 49153 (planRequest v) (Mode.plan.saved v m) :=
    init.then_tail image (by decide) (Replay.direct_call code.clear _)
  have dest : planRequest v 10 = sp+8 := Nat.mod_eq_of_lt (by omega : sp+8 < 2^64)
  have byte : planRequest v 11 = 0 := rfl
  have length : planRequest v 12 = 168 := rfl
  have valid : Link.FillCall domain (planRequest v) (ZstdPC.plan+27) := by
    refine ⟨rfl,?_,?_⟩
    · rw [dest,length]; omega
    rw [dest,length]
    have map : Mapped domain 240 sp := h.mapped
    exact fun i lo hi => map i (by omega) (by omega)
  apply Link.ThroughFills.call jump valid
  intro back w ready mem same
  rw [dest,byte,length] at mem
  have stack : w 2 = sp := same 2 (by decide) rfl
  have dst : w 8 = v 15 := (same 8 (by decide) rfl).trans (Nat.mod_eq_of_lt (h.fits 15))
  have size : w 20 = v 14 := (same 20 (by decide) rfl).trans (Nat.mod_eq_of_lt (h.fits 14))
  have base : w 21 = v 13 := (same 21 (by decide) rfl).trans (Nat.mod_eq_of_lt (h.fits 13))
  have written : Link.AtPC text domain back 6 (ZstdPC.plan+33) (indexRegs rv w)
      (Mode.plan.written v m) := by
    apply image.segment (v := indexRegs rv w) (after := Mode.plan.written v m)
      (by decide) ready mem
    rw [code.init, stack, dst, size, base,
      show rv.plus sp 0 = sp from Nat.mod_eq_of_lt (by omega),
      show rv.plus sp 12 = sp+12 from Nat.mod_eq_of_lt (by omega),
      show rv.plus sp 176 = sp+176 from Nat.mod_eq_of_lt (by omega),
      show rv.low (v 14) = v 14 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.store rfl
      (Link.Reaches.tail _ _ _ _)))
  have count : indexRegs rv w 11 = pages (v 14) := by
    change rv.plus (w 20) 2047 >>> 11 = _
    rw [size, show rv.plus (v 14) 2047 = v 14+2047 from Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow]
    rfl
  obtain ⟨_,t,z,fixed,indices,rest,filled⟩ := code.indices image table good.1 written dst rfl count
  have prepared := filled.then_tail image (by decide) (code.ready _ _)
  have called := prepared.then_tail image (by decide) (Replay.direct_call code.call _)
  exact .done (.inr ⟨_,_,_, Call.ofInit h good (planArgs h same fixed) (fun _ => table)
    (fun _ => indices) (fun i far => rest i (far rfl)), called⟩)

theorem PlanCode.invoke (code : PlanCode (loadLinked text 0) ZstdPC.plan) (image : Link.Image text)
    (h : Entry domain .plan v) (entry : Ready s v (ptr ZstdPC.plan))
    (ram : Covers s m domain) (link : v 1 = address pc)
    (space : Mode.plan.Admit v → Table domain v) :
    Link.ThroughFills text domain (EntryResult text domain .plan v m pc) s := by
  let sp := Mode.plan.stack v
  have top : sp+240 = v 2 := h.top
  have := h.fits 2
  have move : rv.plus (v 2) (2^64-240) = sp := by
    change (v 2+(2^64-240)) % 2^64 = _
    omega
  have enter : Link.AtPC text domain s 11 (if v 15 = 0 then ZstdPC.plan+43 else ZstdPC.plan+11)
      (savedPlan v) (Mode.plan.saved v m) := by
    apply image.segment (v := savedPlan v) (after := Mode.plan.saved v m)
      (dest := address (if v 15 = 0 then ZstdPC.plan+43 else ZstdPC.plan+11)) (by decide) entry ram
    rw [code.enter, move]
    apply Link.Reaches.save (size := 240) (by omega) (by decide)
    split <;> exact Link.Reaches.tail _ _ _ _
  split at enter
  · rename_i null
    refine .done (.inl ⟨fun allowed => allowed.2 rfl null, ?_⟩)
    refine h.pop code.pop image link enter rfl ?_ (m := m) (fun _ _ _ => rfl)
    intro i q ne free
    have other : i ≠ 10 ∧ i ≠ 19 := by
      simp [Mode.slots,planSlots] at free; simp [volatile] at q; omega
    simp only [savedPlan, planRegs, put, other, ne, ↓reduceIte]
  rename_i nonnull
  have check : Link.AtPC text domain s 19
      (if 131072 < v 14 ∧ v 14 ≤ 4000000 then ZstdPC.plan+19 else ZstdPC.plan+43)
      (checkedPlan v) (Mode.plan.saved v m) := by
    apply enter.then_segment image (k := 8) (by decide)
    rw [code.size]
    dsimp only [savedPlan]
    rw [planTail rv v (Mode.plan.stack v)]
    exact planGate (h.fits 14) (checkedPlan v) (Mode.plan.saved v m)
  split at check
  · rename_i cap
    have good : Mode.plan.Admit v := ⟨cap,fun _ => nonnull⟩
    exact planAdmitted code image h good (space good) check
  rename_i invalid
  refine .done (.inl ⟨fun allowed => invalid allowed.1, ?_⟩)
  refine h.pop code.pop image link check rfl ?_ (m := m) (fun _ _ _ => rfl)
  intro i q ne free
  have other : i ≠ 10 ∧ i ≠ 13 ∧ i ≠ 14 ∧ i ≠ 19 ∧ i ≠ 20 ∧ i ≠ 21 := by
    simp [Mode.slots,planSlots] at free; simp [volatile] at q; omega
  simp only [checkedPlan, capRegs, savedPlan, planRegs, put, other, ne, ↓reduceIte]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
