import Zstd.Paged.MatchGrow

/-! A non-overlapping copy ends after a single memcpy. Otherwise
    that first copy writes exactly one period for the doubling loop. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Verifier

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}
variable {dst src n k width step : Nat}


private theorem Span.limit (h : Span domain dst src dist n)
    (regs : CopyRegs w t dst dist n) (source : t 21 = src)
    (hit : Link.AtPC text domain s fuel (ZstdPC.copy+129) t m) :
    ∃ j r, CopyRegs w r dst dist n ∧ r 21 = src ∧ r 22 = min dist n ∧
      Link.AtPC text domain s j (ZstdPC.copy+132) r m := by
  have := h.narrow
  have := h.small
  have test := growCode.limit rv t
  dsimp only at test
  rw [regs.dist,regs.n,show rv.plus dist 0 = dist from Nat.mod_eq_of_lt (by omega)] at test
  have next : CopyRegs w (put t 22 dist) dst dist n := regs.keep (by
    intro j free; simp at free; simp only [put,free,↓reduceIte])
  by_cases short : dist < n
  · rw [if_pos short] at test
    rw [Nat.min_eq_left (Nat.le_of_lt short)]
    exact ⟨_,_,next,source,rfl,hit.then_tail verifier_image (by decide) test⟩
  rw [if_neg short] at test
  rw [Nat.min_eq_right (Nat.le_of_not_lt short)]
  have suffix := growCode.full rv (put t 22 dist)
  rw [show put t 22 dist 8 = n from regs.n,
    show rv.plus n 0 = n from Nat.mod_eq_of_lt (by omega)] at suffix
  have start := hit.then_tail verifier_image (by decide) test
  refine ⟨_,put (put t 22 dist) 22 n,next.keep ?_,source,rfl,
    start.then_tail (k := 1) verifier_image (by decide) suffix⟩
  intro j free
  simp at free
  simp only [put,free,↓reduceIte]

theorem Span.seed (h : Span domain dst src dist n)
    (regs : CopyRegs w t dst dist n) (source : t 21 = src)
    (hit : Link.AtPC text domain s fuel (ZstdPC.copy+129) t m) :
    Link.ThroughMemory text domain (Done domain w (period m dst src dist n)) s := by
  obtain ⟨_,r,next,input,amount,go⟩ := h.limit regs source hit
  let v := seedArgs rv r
  have := h.live
  have := h.room
  have := h.bound
  have := h.narrow
  have args := go.then_tail verifier_image (by decide) (growCode.seed _ _)
  have active : CopyRegs w v dst dist n := next.keep (by
    intro j free; simp at free; simp only [v,seedArgs,put,free,↓reduceIte])
  have dstEq : v 10 = dst := by
    change rv.plus (r 20) 0 = _
    rw [next.dst]
    exact Nat.mod_eq_of_lt (by omega)
  have srcEq : v 11 = src := by
    change rv.plus (r 21) 0 = _
    rw [input]
    exact Nat.mod_eq_of_lt (by omega)
  have size : v 12 = min dist n := by
    change rv.plus (r 22) 0 = _
    rw [amount]
    exact Nat.mod_eq_of_lt (by omega)
  apply h.call args growCode.seedCall dstEq srcEq size (by omega) (by omega)
    (.inl (by omega)) (Or.symm h.apart)
  intro back u ready ram same
  have restored := active.restore same
  rw [period.seed m dst src (Nat.min_le_left dist n)] at ram
  have resume : Resume domain back (ZstdPC.copy+137) u (period m dst src dist (min dist n)) :=
    .inl ⟨ready,ram⟩
  have test := growCode.overlap rv u
  rw [restored.dist,restored.n] at test
  by_cases overlap : dist < n
  · rw [if_pos overlap] at test
    rw [Nat.min_eq_left (Nat.le_of_lt overlap)] at resume amount
    obtain ⟨_,path⟩ := resume.then_tail (by decide) test
    exact h.grow restored ((same 22 (by decide) rfl).trans amount) overlap h.pos
      (Nat.dvd_refl _) path
  rw [if_neg overlap] at test
  rw [Nat.min_eq_right (Nat.le_of_not_lt overlap)] at resume
  obtain ⟨_,path⟩ := resume.then_tail (by decide) test
  exact .done ⟨u,restored.held,.inr ⟨_,path.then_tail verifier_image (by decide)
    (growCode.done _ _)⟩⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
