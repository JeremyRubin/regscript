import ExecReductionLoopStep

/-! The maximum loop selects one byte difference with two branches.
  The previous maximum stays byte-sized, so addiw is an exact copy. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

set_option maxRecDepth 2048
set_option maxHeartbeats 300000

open ReleaseReduction

variable {domain : Nat → Prop} {w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {start fuel acc : Nat} {x y : UInt8} {xs : List UInt8}

private theorem maximumDifference (code : Maximum (loadLinked text 0) start)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+758) w m)
    (source : SourceOp.Borrow domain m (w 13) (x::xs)) (rhs : w 14 = y.toNat) :
    ∃ n, Link.AtPC text domain s n (start+763)
      (put (put w 5 x.toNat) 14 ((x.toNat-y.toNat)+(y.toNat-x.toNat))) m := by
  obtain ⟨mapped, byte⟩ := firstByte source
  let t := put w 5 x.toNat
  by_cases h : x.toNat < y.toNat
  · have next : Link.AtPC text domain s (fuel+2) (start+762) t m := by
      apply hit.then_segment image (by decide)
      rw [code.load]
      refine Link.Reaches.load mapped byte ?_
      rw [rhs, if_pos h]
      exact Link.Reaches.tail _ _ _ _
    have go := code.reverse rv t
    rw [show t 5 = x.toNat from rfl, show t 14 = y.toNat from rhs, subtract y.toNat_lt (Nat.le_of_lt h)] at go
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt h), Nat.zero_add]
    exact ⟨_, next.then_tail image (by decide) go⟩
  have next : Link.AtPC text domain s (fuel+2) (start+760) t m := by
    apply hit.then_segment image (by decide)
    rw [code.load]
    refine Link.Reaches.load mapped byte ?_
    rw [rhs, if_neg h]
    exact Link.Reaches.tail _ _ _ _
  have go := code.forward rv t
  rw [show t 5 = x.toNat from rfl, show t 14 = y.toNat from rhs, subtract x.toNat_lt (by omega)] at go
  rw [Nat.sub_eq_zero_of_le (by omega : y.toNat ≤ x.toNat), Nat.add_zero]
  exact ⟨_, next.then_tail image (by decide) go⟩

private theorem chooseMaximum (code : Maximum (loadLinked text 0) start)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+763) w m)
    (total : w 17 = acc) (small : acc ≤ 255) :
    ∃ t n, Stable w t ∧ t 13 = w 13 ∧ t 16 = w 16 ∧ t 14 = max acc (w 14) ∧
      Link.AtPC text domain s n (start+751) t m := by
  have cast : rv.addWord (w 17) 0 = acc := by
    rw [total]
    simp only [rv, addw, sx]
    split <;> omega
  have select := code.choose rv w
  dsimp only at select
  rw [cast] at select
  by_cases greater : acc < w 14
  · rw [if_pos greater] at select
    refine ⟨put w 17 acc, fuel+2, ?_, rfl, rfl, (Nat.max_eq_right (Nat.le_of_lt greater)).symm, hit.then_tail image (by decide) select⟩
    intro i _ _ _ _ h
    exact if_neg h
  rw [if_neg greater] at select
  have keep := code.retain rv (put w 17 acc)
  rw [show put w 17 acc 17 = acc from rfl, show rv.plus acc 0 = acc from Nat.mod_eq_of_lt (by omega)] at keep
  have next := hit.then_tail image (by decide) select
  refine ⟨put (put w 17 acc) 14 acc, _, ?_, rfl, rfl, (Nat.max_eq_left (Nat.le_of_not_lt greater)).symm, next.then_tail image (by decide) keep⟩
  intro i _ _ h14 _ h17
  simp only [put, h14, h17, ↓reduceIte]

theorem Maximum.run (code : Maximum (loadLinked text 0) start)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+body .linf) w m)
    (source : SourceOp.Borrow domain m (w 13) (x::xs))
    (rhs : w (operand .linf) = y.toNat) (total : w (accumulator .linf) = acc)
    (small : acc ≤ 255) :
    Stepped text domain s start .linf w m (ReleaseReduction.step .linf acc (x,y)) := by
  obtain ⟨_, diff⟩ := maximumDifference code image hit source rhs
  obtain ⟨t, _, stable, left, right, result, chosen⟩ := chooseMaximum code image diff total small
  change t 13 = w 13 at left
  change t 16 = w 16 at right
  change t 14 = max acc ((x.toNat-y.toNat)+(y.toNat-x.toNat)) at result
  have inc := code.update rv t
  have exactCopy : rv.plus (t 14) 0 = t 14 := by
    have := x.toNat_lt
    have := y.toNat_lt
    exact Nat.mod_eq_of_lt (by omega)
  rw [left, right, exactCopy] at inc
  have updated := chosen.then_tail image (by decide) inc
  refine ⟨put (put (put t 13 (rv.plus (w 13) 1)) 16 (rv.plus (w 16) 1)) 17 (t 14), _,
    ⟨?_, rfl, rfl, result, result⟩, updated⟩
  intro i h5 h13 h14 h16 h17
  simp only [put, h13, h16, h17, ↓reduceIte, stable i h5 h13 h14 h16 h17, h5, h14]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
