import Zstd.Paged.EntryFields
import Zstd.Paged.EntryReturn

/-! The visitor does not require a non-null callback. The decoder
    receives the caller's callback and opaque argument unchanged. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {text : List Nat} {s : Cpu} {m : RAM} {v w : Registers} {pc : Nat}

private theorem visitTail (op : Alu) (v : Registers) (sp : Nat) :
    let t := capRegs op (put v 2 sp) 18 19
    (if t 13 ≥ t 14 then Trace.tail (address (ZstdPC.paged+19)) t else .tail (address (ZstdPC.paged+17)) t) =
    (if biased op (op.plus (v 14) 0) ≥ threshold op then Trace.tail (address (ZstdPC.paged+19)) t
      else .tail (address (ZstdPC.paged+17)) t) := rfl

private theorem visitGate {n : Nat} (fit : n < 2^64) (r : Registers) (a : RAM) :
    Link.Reaches domain
      (if biased rv (rv.plus n 0) ≥ threshold rv then .tail (address (ZstdPC.paged+19)) r
        else .tail (address (ZstdPC.paged+17)) r) a
      ⟨address (if 131072 < n ∧ n ≤ 4000000 then ZstdPC.paged+19 else ZstdPC.paged+17), r, a⟩ := by
  by_cases ok : 131072 < n ∧ n ≤ 4000000
  · rw [if_pos ((capTest fit).mpr ok), if_pos ok]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg (mt (capTest fit).mp ok), if_neg ok]
  exact Link.Reaches.tail _ _ _ _

private def checkedVisit (v : Registers) := capRegs rv (put v 2 (Mode.visit.stack v)) 18 19
private def visitRequest (v : Registers) :=
  put (visitClear rv (checkedVisit v)) 1 (address (ZstdPC.paged+30))

private theorem visitArgs (h : Entry domain .visit v) (same : Restores (visitRequest v) w) :
    Arguments .visit v (put (callRegs rv w 8 21 22 20) 1 (address (ZstdPC.paged+40))) := by
  have sp : w 2 = Mode.visit.stack v := same 2 (by decide) rfl
  have := h.top
  have := h.fits 2
  refine ⟨rfl, sp, ?_, ?_, ?_, ?_, ?_⟩
  · change rv.plus (w 21) 0 = _
    rw [same 21 (by decide) rfl,
      show visitRequest v 21 = v 10 from Nat.mod_eq_of_lt (h.fits 10)]
    exact Nat.mod_eq_of_lt (h.fits 10)
  · change rv.plus (w 22) 0 = _
    rw [same 22 (by decide) rfl,
      show visitRequest v 22 = v 11 from Nat.mod_eq_of_lt (h.fits 11)]
    exact Nat.mod_eq_of_lt (h.fits 11)
  · change rv.plus (w 20) 0 = _
    rw [same 20 (by decide) rfl,
      show visitRequest v 20 = v 12 from Nat.mod_eq_of_lt (h.fits 12)]
    exact Nat.mod_eq_of_lt (h.fits 12)
  · change rv.plus (w 2) 8 = _
    rw [sp]
    have := h.record.2
    exact Nat.mod_eq_of_lt (by omega : Mode.visit.output v < 2^64)
  intro i q ne free
  have other : i ≠ 1 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 ∧
      i ≠ 14 ∧ i ≠ 18 ∧ i ≠ 19 ∧ i ≠ 20 ∧ i ≠ 21 ∧ i ≠ 22 := by
    simp [Mode.slots,visitSlots] at free; simp [volatile] at q; omega
  simp only [callRegs, put, other, ↓reduceIte]
  rw [same _ other.1 q]
  simp only [visitRequest, visitClear, checkedVisit, capRegs, put, ne, other, ↓reduceIte]

theorem VisitCode.invoke (code : VisitCode (loadLinked text 0) ZstdPC.paged) (image : Link.Image text)
    (h : Entry domain .visit v) (entry : Ready s v (ptr ZstdPC.paged))
    (ram : Covers s m domain) (link : v 1 = address pc) :
    Link.ThroughFills text domain (EntryResult text domain .visit v m pc) s := by
  let sp := Mode.visit.stack v
  have top : sp+256 = v 2 := h.top
  have := h.fits 2
  have move : rv.plus (v 2) (2^64-256) = sp := by
    change (v 2+(2^64-256)) % 2^64 = _
    omega
  have enter : Link.AtPC text domain s 17
      (if 131072 < v 14 ∧ v 14 ≤ 4000000 then ZstdPC.paged+19 else ZstdPC.paged+17)
      (checkedVisit v) (Mode.visit.saved v m) := by
    apply image.segment (v := checkedVisit v) (after := Mode.visit.saved v m)
      (dest := address (if 131072 < v 14 ∧ v 14 ≤ 4000000 then ZstdPC.paged+19 else ZstdPC.paged+17))
      (by decide) entry ram
    rw [code.enter, move]
    apply Link.Reaches.save (size := 256) (by omega) (by decide)
    rw [visitTail rv v sp]
    exact visitGate (h.fits 14) (checkedVisit v) (Mode.visit.saved v m)
  split at enter
  · rename_i cap
    have good : Mode.visit.Admit v := ⟨cap, by simp⟩
    have init := enter.then_tail image (by decide) (code.prepare _ _)
    have jump : Link.AtPC text domain s 28 49153 (visitRequest v) (Mode.visit.saved v m) :=
      init.then_tail image (by decide) (Replay.direct_call code.clear _)
    have dest : visitRequest v 10 = sp+16 := by
      change rv.plus (rv.plus sp 16) 0 = _
      rw [show rv.plus sp 16 = sp+16 from Nat.mod_eq_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have byte : visitRequest v 11 = 0 := rfl
    have length : visitRequest v 12 = 176 := rfl
    have valid : Link.FillCall domain (visitRequest v) (ZstdPC.paged+30) := by
      refine ⟨rfl,?_,?_⟩
      · rw [dest,length]; omega
      rw [dest,length]
      have map : Mapped domain 256 sp := h.mapped
      exact fun i lo hi => map i (by omega) (by omega)
    apply Link.ThroughFills.call jump valid
    intro back w ready mem same
    rw [dest,byte,length] at mem
    have stack : w 2 = sp := same 2 (by decide) rfl
    have arg : w 8 = v 16 := (same 8 (by decide) rfl).trans (Nat.mod_eq_of_lt (h.fits 16))
    have visit : w 9 = v 15 := (same 9 (by decide) rfl).trans (Nat.mod_eq_of_lt (h.fits 15))
    have size : w 18 = v 14 := (same 18 (by decide) rfl).trans (Nat.mod_eq_of_lt (h.fits 14))
    have base : w 19 = v 13 := (same 19 (by decide) rfl).trans (Nat.mod_eq_of_lt (h.fits 13))
    have written : Link.AtPC text domain back 8 (ZstdPC.paged+38) (callRegs rv w 8 21 22 20)
        (Mode.visit.written v m) := by
      apply image.segment (v := callRegs rv w 8 21 22 20) (after := Mode.visit.written v m)
        (by decide) ready mem
      rw [code.init, stack, arg, visit, size, base,
        show rv.plus sp 8 = sp+8 from Nat.mod_eq_of_lt (by omega),
        show rv.plus sp 20 = sp+20 from Nat.mod_eq_of_lt (by omega),
        show rv.plus sp 168 = sp+168 from Nat.mod_eq_of_lt (by omega),
        show rv.plus sp 176 = sp+176 from Nat.mod_eq_of_lt (by omega),
        show rv.low (v 14) = v 14 from Nat.mod_eq_of_lt (by omega)]
      exact Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.store rfl
        (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _))))
    exact .done (.inr ⟨_,_,_, Call.ofInit h good (visitArgs h same) (by simp) (by simp)
      (fun _ _ => rfl), written.then_tail image (by decide) (Replay.direct_call code.call _)⟩)
  rename_i invalid
  have pop := enter.then_tail image (by decide) (code.reject _ _)
  apply Link.ThroughFills.done
  refine .inl ⟨fun allowed => invalid allowed.1, ?_⟩
  refine h.pop code.pop image link pop rfl ?_ (m := m) (fun _ _ _ => rfl)
  intro i q ne free
  have other : i ≠ 10 ∧ i ≠ 13 ∧ i ≠ 14 ∧ i ≠ 18 ∧ i ≠ 19 := by
    simp [Mode.slots,visitSlots] at free; simp [volatile] at q; omega
  simp only [checkedVisit, capRegs, put, other, ne, ↓reduceIte]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
