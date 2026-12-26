import Zstd.Paged.MatchFrameCode
import Zstd.Paged.MatchOutput

/-! Return paths use only the saved words. No temporary register in
    the match helper carries live caller data across memcpy. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

def sp (w : Registers) := w 2-112

def saved (w : Registers) (m : RAM) := applyStores (Spill.saves w (sp w) slots) m

structure Frame (domain : Nat → Prop) (w : Registers) : Prop where
  room : 112 ≤ w 2
  stack : Mapped domain 112 (sp w)
  fits : ∀ i, w i < 2^64

structure Fixed (w t : Registers) : Prop where
  stack : t 2 = sp w
  other : ∀ i, volatile i = false → i ≠ 2 → i ∉ slots.map Prod.fst → t i = w i

def Spills (w : Registers) (m a : RAM) :=
  ∀ i, sp w+8 ≤ i → i < w 2 → a i = saved w m i

structure Active (w t : Registers) (o : Output) (dist len : Nat) : Prop extends Fixed w t where
  distance : t 9 = dist
  output : t 18 = o.ptr
  threshold : t 23 = 3
  short : t 24 = 62
  remaining : t 26 = len
  page : t 27 = 2048

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}

variable {text : List Nat} {start : Nat}

theorem Frame.top (f : Frame domain w) : sp w+112 = w 2 := Nat.sub_add_cancel f.room

theorem Frame.bounds : ∀ x ∈ slots, 8 ≤ x.2 ∧ x.2+8 ≤ 112 := by decide

theorem Frame.inside : ∀ x ∈ slots, x.2+8 ≤ 112 := fun x hx => (Frame.bounds x hx).2

theorem saved.outside (f : Frame domain w) (m : RAM) (i : Nat)
    (away : i < sp w+8 ∨ w 2 ≤ i) : saved w m i = m i := by
  have := f.top
  apply Spill.untouched_byte
  intro x mem
  have := Frame.bounds x mem
  omega

theorem FrameCode.exit (code : FrameCode (loadLinked text 0) start) (img : Link.Image text)
    (frame : Frame domain w) (link : w 1 = address pc) (same : Fixed w t)
    (spills : Spills w m a) (status : t 19 ≤ 1)
    (hit : Link.AtPC text domain s fuel (start+207) t a) :
    ∃ u, Preserved w u ∧ u 10 = t 19 ∧ Link.AtPC text domain s (fuel+16) pc u a := by
  have pop := hit.then_tail img (by decide) (code.status _ _)
  have := frame.top
  have stack := same.stack
  have old := Link.saved_words (m := m) (base := sp w) frame.fits Frame.inside (by decide)
  let r := put t 10 (rv.plus (t 19) 0)
  have keep (i : Nat) (q : volatile i = false) (ne : i ≠ 2)
      (free : i ∉ slots.map Prod.fst) : r i = w i := by
    rw [show r i = t i from if_neg (by simp [volatile] at q; omega),same.other i q ne free]
  have savedReg (x : Nat × Nat) (member : x ∈ slots) :
      x.2+8 ≤ 112 ∧ Mapped domain 8 (t 2+x.2) ∧ readLE a 8 (t 2+x.2) = w x.1 := by
    have := Frame.bounds x member
    rw [stack]
    exact ⟨this.2,fun i l h => frame.stack i (by omega) (by omega),
      (read_same _ _ fun i l h => spills i (by omega) (by omega)).trans (old _ member)⟩
  obtain ⟨u,preserved,result,done⟩ := code.pop.run img pop (by change t 2+112 = _; omega)
    (frame.fits 2) link (by decide) (by decide) (by decide) keep savedReg
  exact ⟨u,preserved,result.trans (Nat.mod_eq_of_lt (by omega : t 19+0 < 2^64)),done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
