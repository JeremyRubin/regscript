import ExecReductionLoopStep

/-! Both distance loops subtract the smaller byte from the larger.
  The square and the sum fit before narrowing to a machine word. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

set_option maxRecDepth 1024
set_option maxHeartbeats 120000

open ReleaseReduction

variable {domain : Nat → Prop} {w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {start fuel acc : Nat} {x y : UInt8} {xs : List UInt8} {square : Bool}

def norm (square : Bool) : Mode := if square then .l2sq else .l1

private theorem difference (code : Distance (loadLinked text 0) start square)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start + if square then 742 else 560) w m)
    (source : SourceOp.Borrow domain m (w 13) (x::xs)) (rhs : w 17 = y.toNat) :
    ∃ n, Link.AtPC text domain s n (start + if square then 734 else 553)
      (put (put w 5 x.toNat) 17 ((x.toNat-y.toNat)+(y.toNat-x.toNat))) m := by
  obtain ⟨mapped, byte⟩ := firstByte source
  let t := put w 5 x.toNat
  by_cases h : x.toNat ≥ y.toNat
  · have next : Link.AtPC text domain s (fuel+2) (start + if square then 733 else 552) t m := by
      apply hit.then_segment image (by decide)
      rw [code.load]
      refine Link.Reaches.load mapped byte ?_
      rw [rhs, if_pos h]
      exact Link.Reaches.tail _ _ _ _
    have go := code.forward rv t
    rw [show t 5 = x.toNat from rfl, show t 17 = y.toNat from rhs, subtract x.toNat_lt h] at go
    rw [Nat.sub_eq_zero_of_le h, Nat.add_zero]
    exact ⟨_, next.then_tail image (by decide) go⟩
  have next : Link.AtPC text domain s (fuel+2) (start + if square then 744 else 562) t m := by
    apply hit.then_segment image (by decide)
    rw [code.load]
    refine Link.Reaches.load mapped byte ?_
    rw [rhs, if_neg h]
    exact Link.Reaches.tail _ _ _ _
  have go := code.reverse rv t
  rw [show t 5 = x.toNat from rfl, show t 17 = y.toNat from rhs, subtract y.toNat_lt (by omega)] at go
  rw [Nat.sub_eq_zero_of_le (by omega : x.toNat ≤ y.toNat), Nat.zero_add]
  exact ⟨_, next.then_tail image (by decide) go⟩

private theorem distanceStep (total : w 14 = acc) (bound : ReleaseReduction.step (norm square) acc (x,y) < 2^32) :
    let diff := (x.toNat-y.toNat)+(y.toNat-x.toNat)
    let t := put (put w 5 x.toNat) 17 diff
    Applied (norm square) w (distanceRegs square rv t) (ReleaseReduction.step (norm square) acc (x,y)) := by
  intro diff t
  have := x.toNat_lt
  have := y.toNat_lt
  have d : diff ≤ 255 := by unfold diff; omega
  have sq := Nat.mul_le_mul d d
  cases square with
  | false =>
    change acc+diff < 2^32 at bound
    have sum : rv.plus diff (w 14) = acc+diff := by
      rw [total]
      exact (Nat.mod_eq_of_lt (by omega : diff+acc < 2^64)).trans (Nat.add_comm _ _)
    refine ⟨?_, rfl, rfl, sum, sum⟩
    intro i h5 h13 h14 h16 h17
    simp only [distanceRegs, t, put, h5, h13, h14, h16, h17, Bool.false_eq_true, ↓reduceIte]
  | true =>
    change acc+diff*diff < 2^32 at bound
    have sum : rv.plus (rv.mul diff diff) (w 14) = acc+diff*diff := by
      rw [total, show rv.mul diff diff = diff*diff from Nat.mod_eq_of_lt (by omega)]
      exact (Nat.mod_eq_of_lt (by omega : diff*diff+acc < 2^64)).trans (Nat.add_comm _ _)
    refine ⟨?_, rfl, rfl, sum, sum⟩
    intro i h5 h13 h14 h16 h17
    simp only [distanceRegs, t, put, h5, h13, h14, h16, h17, ↓reduceIte]

theorem Distance.run (code : Distance (loadLinked text 0) start square)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+body (norm square)) w m)
    (source : SourceOp.Borrow domain m (w 13) (x::xs))
    (rhs : w (operand (norm square)) = y.toNat) (total : w (accumulator (norm square)) = acc)
    (bound : ReleaseReduction.step (norm square) acc (x,y) < 2^32) :
    Stepped text domain s start (norm square) w m (ReleaseReduction.step (norm square) acc (x,y)) := by
  have applyStep := distanceStep (w := w) (by cases square <;> exact total) bound
  cases square <;> {
    obtain ⟨_, next⟩ := difference code image hit source rhs
    exact ⟨_, _, applyStep, next.then_tail image (by decide) (code.add rv _)⟩
  }

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
