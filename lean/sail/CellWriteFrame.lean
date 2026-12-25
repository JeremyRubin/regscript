import CellWriteCode

/-! Hold the seven saved registers through any local path or host
  call that leaves the spill bytes intact. -/
namespace RegScript.RV64.SailProof.CellWrite

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc p n d fuel cell index workspace slot ptr width shadow : Nat}

def Fixed (w t : Registers) :=
  ∀ i, volatile i = false → i ∉ slots.map Prod.fst → t i = w i

theorem Fixed.refl (w : Registers) : Fixed w w := fun _ _ _ => rfl

theorem Fixed.put (same : Fixed w t) (i x : Nat) (ok : volatile i = true ∨ i ∈ slots.map Prod.fst) :
    Fixed w (RV64.put t i x) := by
  intro j quiet outside
  have ne : j ≠ i := by rintro rfl; simp [quiet, outside] at ok
  exact (if_neg ne).trans (same j quiet outside)

structure Frame (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) : Prop where
  stack : Stack domain v pc
  sp : w 2 = base v
  fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ slots.map Prod.fst → w i = v i
  stored : ∀ x ∈ slots, readLE m 8 (base v+x.2) = v x.1

theorem Stack.frame (stack : Stack domain v pc) :
    Frame domain v (put v 2 (base v)) pc (saved v m) := by
  refine ⟨stack, rfl, fun i _ ne _ => if_neg ne, ?_⟩
  exact Link.saved_words (size := 64) stack.fits (fun x h => (slots.inside x h).2) (by decide)

theorem Frame.move (h : Frame domain v w pc m) (same : Fixed w t) :
    Frame domain v t pc m :=
  ⟨h.stack, (same 2 rfl (by decide)).trans h.sp,
    fun i quiet ne away => (same i quiet away).trans (h.fixed i quiet ne away), h.stored⟩

theorem Frame.keep (h : Frame domain v w pc m)
    (same : ∀ k, base v+8 ≤ k → k < v 2 → a k = m k) : Frame domain v w pc a := by
  have := h.stack.top
  refine ⟨h.stack, h.sp, h.fixed, ?_⟩
  intro x mem
  have := slots.inside x mem
  exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans (h.stored x mem)

theorem Frame.finish (h : Frame domain v w pc m) (code : Layout (loadLinked text 0) cell)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (cell+70) w m) :
    ∃ t, Preserved v t ∧ t 10 = w 10 ∧ Link.AtPC text domain s (fuel+9) pc t m := by
  refine code.pop.run image hit (by rw [h.sp, h.stack.top]) (h.stack.fits 2) h.stack.link
    (by decide) (by decide) (by decide) h.fixed ?_
  intro x member
  have bounds := slots.inside x member
  rw [h.sp]
  exact ⟨bounds.2, fun k lo hi => h.stack.mapped k (by omega) (by omega), h.stored x member⟩

theorem Frame.success (h : Frame domain v w pc m) (code : Layout (loadLinked text 0) cell)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (cell+69) w m) :
    ∃ t, Preserved v t ∧ t 10 = 1 ∧ Link.AtPC text domain s (fuel+10) pc t m :=
  (h.move ((Fixed.refl w).put 10 _ (by decide))).finish code image
    (hit.then_tail image (by decide) (code.success rv w))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.CellWrite
