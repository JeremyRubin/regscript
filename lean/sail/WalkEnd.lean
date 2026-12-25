import WalkEntry

/-! At end of input the outermost range completes immediately.
This branch is shared by execution and scan. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure EndCode (code : List Insn) (start : Nat) : Prop where
  depth : ∀ op w, runSegment code op 2 (start+10) w =
    .read 4 (op.plus (w 12) 460) fun depth =>
      let n := op.signed 32 depth
      let t := put w 14 n
      if n = 0 then .tail (address (start+97)) t else .tail (address (start+12)) t
  complete : ∀ op w, runSegment code op 2 (start+97) w =
    .tail (address (start+161)) (put w 10 (op.plus 0 1))

variable {domain : Nat → Prop} {v : Registers} {pc p len start : Nat}
  {m : RAM} {s : Cpu} {text : List Nat}

structure Outermost (domain : Nat → Prop) (v : Registers) (m : RAM) : Prop where
  room : v 12+464 ≤ 2^64
  mapped : Mapped domain 4 (v 12+460)
  apart : v 12+464 ≤ base v ∨ v 2 ≤ v 12+460
  depth : readLE m 4 (v 12+460) = 0

theorem EndCode.finish (code : EndCode (loadLinked text 0) start) (image : Link.Image text)
    (push : Entry (loadLinked text 0) start)
    (pop : Link.Epilogue (loadLinked text 0) (start+161) 80 slots)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m [])
    (outer : Outermost domain v m) :
    ∃ t, Preserved v t ∧ t 10 = 1 ∧ Link.AtPC text domain s 21 pc t (saved v m) := by
  have hit := push.inspect image entry ram h input
  simp only [List.length_nil, Nat.sub_zero, ne_eq, not_true_eq_false, if_false] at hit
  have depth : readLE (saved v m) 4 (v 12+460) = 0 := by
    refine (read_same _ _ ?_).trans outer.depth
    intro i lo hi
    apply Spill.untouched_byte
    intro x mem
    have := spills x mem
    have := h.top
    have := outer.apart
    omega
  let w := put (opened v len len) 14 0
  have done : Link.AtPC text domain s 12 (start+97) w (saved v m) := by
    apply hit.then_segment image (k := 2) (by decide)
    rw [code.depth, show opened v len len 12 = v 12 from rfl,
      show rv.plus (v 12) 460 = v 12+460 from Nat.mod_eq_of_lt (by have := outer.room; omega)]
    refine Link.Reaches.load outer.mapped depth ?_
    dsimp only
    rw [if_pos (show rv.signed 32 0 = 0 by decide)]
    exact Link.Reaches.tail _ _ _ _
  have ret := done.then_tail image (by decide) (code.complete rv w)
  refine pop.run image ret h.top (h.fits 2) h.link (by decide) (by decide) (by decide) ?_ ?_
  · intro i quiet other free
    have ne : i ≠ 18 := by
      intro eq
      subst i
      exact free (by decide)
    have temp : i ≠ 10 ∧ i ≠ 14 ∧ i ≠ 16 ∧ i ≠ 17 := by
      simp [volatile] at quiet; omega
    simp only [w, opened, put, other, ne, temp, ↓reduceIte]
  intro x mem
  have bounds := spills x mem
  have := h.top
  have := h.room
  refine ⟨bounds.2, ?_, Link.saved_words (size := 80) (base := base v) (m := m) h.fits
    (fun y member => (spills y member).2) (by decide +kernel) x mem⟩
  change Mapped domain 8 (base v+x.2)
  exact fun i lo hi => h.stack i (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
