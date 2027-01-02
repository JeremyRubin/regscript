import ExecTapData
import Link.CallRegisters

/-! The TAPBRANCH frame stores thirteen saved registers above the
  input spans and SHA scratch. Nested SHA calls reserve 720 bytes. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Tap

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Verifier Extensions

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc fuel start byte operand word sha update writer : Nat}
  {sp machine pool idx p q n i : Nat} {xs ys : Bytes}

structure Space (domain : Nat → Prop) (sp : Nat) : Prop where
  below : 0x1cbb0+720 ≤ sp
  fits : sp+272 < 2^64
  mapped : Mapped domain 992 (sp-720)

theorem Space.addr (h : Space domain sp) {k : Nat} (small : k ≤ 272) :
    rv.plus sp k = sp+k := by
  have := h.fits
  exact Nat.mod_eq_of_lt (by omega)

theorem Space.slot (h : Space domain sp) {k size : Nat} (small : k+size ≤ 272) :
    Mapped domain size (sp+k) := by
  have := h.below
  exact fun j lo hi => h.mapped j (by omega) (by omega)

def base (v : Registers) := v 2 - 272
def saved (v : Registers) (m : RAM) := applyStores (Spill.saves v (base v) slots) m

structure Stack (domain : Nat → Prop) (v : Registers) (pc : Nat) : Prop where
  fits : ∀ i, v i < 2^64
  link : v 1 = address pc
  room : 272 ≤ v 2
  space : Space domain (base v)

theorem slots.inside : ∀ x ∈ slots, 168 ≤ x.2 ∧ x.2+8 ≤ 272 := by decide

theorem saved.keep {k : Nat} (room : 272 ≤ v 2) (away : k < base v+168 ∨ v 2 ≤ k) :
    saved v m k = m k := by
  apply Spill.untouched_byte
  intro x present
  have := slots.inside x present
  unfold base at *
  omega

theorem Stack.top (stack : Stack domain v pc) : base v+272 = v 2 :=
  Nat.sub_add_cancel stack.room

structure Frame (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) : Prop where
  stack : Stack domain v pc
  sp : w 2 = base v
  fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ slots.map Prod.fst → w i = v i
  stored : ∀ x ∈ slots, readLE m 8 (base v+x.2) = v x.1

theorem Frame.put (h : Frame domain v w pc m) (i x : Nat)
    (ok : volatile i = true ∨ i ∈ slots.map Prod.fst) :
    Frame domain v (RV64.put w i x) pc m := by
  refine ⟨h.stack, ?_, ?_, h.stored⟩
  · have ne : 2 ≠ i := by rintro rfl; contradiction
    exact (if_neg ne).trans h.sp
  intro j quiet sp outside
  have ne : j ≠ i := by rintro rfl; simp [quiet, outside] at ok
  exact (if_neg ne).trans (h.fixed j quiet sp outside)

/-- A callback may clobber the link register. Its saved value is on the stack. -/
theorem Frame.resume (h : Frame domain v w pc m) (regs : Restores w t)
    (same : ∀ k, base v+168 ≤ k → k < v 2 → a k = m k) : Frame domain v t pc a := by
  have := h.stack.top
  refine ⟨h.stack, (regs 2 (by decide) rfl).trans h.sp, ?_, ?_⟩
  · intro i quiet sp outside
    exact (regs i (by rintro rfl; exact outside (by decide)) quiet).trans
      (h.fixed i quiet sp outside)
  intro x mem
  have := slots.inside x mem
  exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans (h.stored x mem)

theorem Frame.keep (h : Frame domain v w pc m) (regs : Preserved w t)
    (same : ∀ k, base v+168 ≤ k → k < v 2 → a k = m k) : Frame domain v t pc a :=
  h.resume (fun i _ => regs i) same


theorem Code.enter (code : Code (loadLinked text 0) start byte operand word sha writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel start v m)
    (stack : Stack domain v pc) :
    let r := setupRegs rv (put v 2 (base v))
    let t := put r 1 (address (start+20))
    Frame domain v t pc (saved v m) ∧ t 8 = v 12 ∧ t 9 = v 10 ∧ t 18 = v 11 ∧
      t 10 = v 10 ∧ t 11 = v 11 ∧ t 12 = base v+152 ∧
      Link.AtPC text domain s (fuel+14+4+2) operand t (saved v m) := by
  intro r t
  have := stack.fits 2
  have := stack.room
  have top := stack.top
  have sp : rv.plus (v 2) (2^64-272) = base v := by simp only [rv,add,base]; omega
  have clean (i : Nat) : rv.plus (v i) 0 = v i := Nat.mod_eq_of_lt (stack.fits i)
  have prep : Link.AtPC text domain s (fuel+14) (start+14) (put v 2 (base v)) (saved v m) := by
    apply hit.then_segment image (by decide)
    rw [code.push]
    dsimp only
    rw [sp]
    exact Link.Reaches.save (size := 272) (by omega) (fun x h => (slots.inside x h).2)
      (Link.Reaches.tail _ _ _ _)
  have next := prep.then_tail image (by decide) (code.setup rv _)
  refine ⟨?_,clean 12,clean 10,clean 11,rfl,rfl,stack.space.addr (by decide),
    next.then_tail image (by decide) (Replay.direct_call code.nodeCall _)⟩
  unfold t r setupRegs
  iterate 5 refine Frame.put ?_ _ _ (by decide)
  exact ⟨stack,rfl,fun i _ ne _ => if_neg ne,hit.saved (size := 272) (by decide)
    (fun x h => (slots.inside x h).2) (by decide)⟩

theorem Frame.finish (h : Frame domain v w pc m) (code : Code (loadLinked text 0) start byte operand word sha writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+203) w m) :
    ∃ t, Preserved v t ∧ t 10 = w 10 ∧ Link.AtPC text domain s (fuel+15) pc t m := by
  refine code.pop.run image hit (by rw [h.sp, h.stack.top]) (h.stack.fits 2) h.stack.link
    (by decide) (by decide) (by decide) h.fixed ?_
  intro x member
  have bounds := slots.inside x member
  rw [h.sp]
  exact ⟨bounds.2, fun k lo hi => h.stack.space.slot bounds.2 k lo hi, h.stored x member⟩


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
