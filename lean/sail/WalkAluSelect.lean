import WalkAluFetch
import WalkAluTags
import WalkAluPolicy

/-! Resolve the ALU instruction or take the invalid Boolean exit before calling the policy kernel. -/
namespace RegScript.RV64.SailProof.WalkBatch.Grouped

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site byte fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b x y : UInt8}

variable {policy : Nat}

def Selected (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v u : Registers)
    (pc site policy : Nat) (m a : RAM) (dst : Nat) (x y : UInt8) :=
  match Extensions.Alu.decode x y with
  | none => ∃ n t, Nested layout domain v pc u m t a ∧ t 10 = 0 ∧
      Link.AtPC text domain s n (site+78) t a
  | some [kind,l,r] =>
    ∃ n w t z, PolicyInput domain w t site z l r kind ∧ w 9 = v 10 ∧ w 8 = dst ∧
      Nested layout domain v pc u m t z ∧ (∀ i, layout.bottom v+40 ≤ i → z i = a i) ∧
      Link.AtPC text domain s n policy t z
  | _ => False

theorem ExecCode.select (code : ExecCode (loadLinked text 0) site) (image : Link.Image text)
    (pol : PolicyCode (loadLinked text 0) site policy) (h : Caller domain v pc p len)
    (hit : Link.AtPC text domain s fuel (site+20) w a) (frame : Nested layout domain v pc u m w a)
    (rom : Link.Rodata domain dataAddress rodata a)
    (safe : 0x1c2dc+10 ≤ w 2 ∨ w 2+80 ≤ 0x1c2dc)
    (mode : w 18 = 0) (machine : w 9 = v 10) (bound : Extensions.Alu.slot x y < 996)
    (left : readLE a 1 (w 2+39) = x.toNat) (right : readLE a 1 (w 2+38) = y.toNat) :
    Selected text domain s v u pc site policy m a (w 8) x y := by
  obtain ⟨_, q, e, regs, entry, small, fields, atCheck⟩ :=
    code.fetch image h hit frame rom mode bound left right
  have size : Extensions.Alu.kinds.size = 10 := rfl
  have op := Array.getElem?_eq_getElem (xs := Extensions.Alu.kinds)
    (i := e / 256) (by omega)
  unfold Selected
  rw [decode_eq entry op]
  obtain ⟨_, t, kept, result⟩ := code.check image atCheck fields
  rcases result with ⟨valid, value, l, r, pass⟩ | ⟨invalid, fail, out⟩
  case inr =>
    rw [if_neg invalid]
    exact ⟨_, _, frame.resume (regs.trans kept), fail, out⟩
  rw [if_pos valid]
  have hold := regs.trans kept
  have top : t 2 = layout.bottom v := (hold 2 rfl).trans frame.sp
  have := h.fits 2
  have := h.top
  have := layout.top h
  have : layout.size = 80 := rfl
  obtain ⟨_, f, saved, idx, rightByte, store⟩ :=
    code.emitTags image pass (by omega) value l r
  let c := storeLE a 1 (t 2+36) (tag (lhs e x)).toNat
  have n : Nested layout domain v pc u m f c := by
    unfold c
    rw [top]
    exact (frame.resume (hold.trans saved)).store h (layout.inner h (by decide) (by decide)) _
  have table : KindTable domain c := by
    intro i kind found
    obtain ⟨mapped, read⟩ := kindTable rom found
    have := (Array.getElem?_eq_some_iff.mp found).choose
    have := hold 2 rfl
    exact ⟨mapped, (read_disjoint _ _ _ _ _ _ (by omega)).trans read⟩
  have sp := saved 2 rfl
  have base := hold 2 rfl
  have first : readLE c 1 (f 2+36) = (tag (lhs e x)).toNat := by
    rw [sp]; exact read_store _ _ _ _ (UInt8.toNat_lt _)
  conv at op => lhs; rw [← idx]
  obtain ⟨t', call, nested, finish⟩ :=
    pol.enter image h n store table (by omega) op first rightByte
  refine ⟨_, f, t', _, call, ((hold.trans saved) 9 rfl).trans machine,
    (hold.trans saved) 8 rfl, nested, ?_, finish⟩
  intro i above
  exact (readerRAM.keep (by omega)).trans (store_outside _ _ _ _ _ (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Grouped
