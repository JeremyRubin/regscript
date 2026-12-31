import ExecReductionLoopStep

/-! The maximum loops compare the byte-sized previous maximum with
    the new magnitude. Both branches rejoin at the pointer increment. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {start fuel acc : Nat} {x y : UInt8} {xs : List UInt8}
  {vector : Bool}

private def chosen (op : Alu) (vector : Bool) (w : Registers) (x y : UInt8) (keep : Bool) :=
  let t := compared vector op w x.toNat y.toNat
  moved vector op (if keep then retained vector op t else t)

private theorem chosenValue (op : Alu) (keep : Bool) :
    chosen op vector w x y keep (accReg .linf vector) =
      if keep then op.plus (op.mask (w (accReg .linf vector)) 255) 0
      else
        let d := op.minus x.toNat y.toNat
        op.plus (op.minus (magnitude op d) (sign d)) 0 := by
  cases keep <;> cases vector <;> rfl

private theorem applied (total : w (accReg .linf vector) = acc) (small : acc ≤ 255)
    (keep : Bool) :
    let diff := (x.toNat-y.toNat)+(y.toNat-x.toNat)
    Applied .linf vector w (chosen rv vector w x y keep) (if keep then acc else diff) := by
  have old : rv.mask (w (accReg .linf vector)) 255 = acc := by
    rw [total]
    exact (Nat.and_two_pow_sub_one_eq_mod acc 8).trans (Nat.mod_eq_of_lt (by omega))
  let d := rv.minus x.toNat y.toNat
  have new : rv.plus (rv.minus (magnitude rv d) (sign d)) 0 =
      (x.toNat-y.toNat)+(y.toNat-x.toNat) := by
    have := x.toNat_lt
    have := y.toNat_lt
    rw [show rv.minus (magnitude rv d) (sign d) = _ from (absolute x y).1]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i h11 h12 h13 h14 h18 h19
    cases keep <;> cases vector <;>
      simp [chosen, moved, retained, compared, advance, accReg, wide, put,
        h11, h12, h13, h14, h18, h19]
  · cases keep <;> cases vector <;> rfl
  · cases keep <;> cases vector <;> rfl
  rw [chosenValue]
  have kept : rv.plus (rv.mask (w (accReg .linf vector)) 255) 0 = acc := by
    rw [old]; exact Nat.mod_eq_of_lt (by omega)
  split <;> first | exact kept | exact new

theorem Maximum.run (code : Maximum (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+head .linf vector) w m)
    (left : SourceOp.Borrow domain m (w 18) (x::xs)) (right : Operand domain m w vector y)
    (total : w (accReg .linf vector) = acc) (small : acc ≤ 255) :
    Stepped text domain s start .linf vector w m (ReleaseReduction.step .linf acc (x,y)) := by
  let t := compared vector rv w x.toNat y.toNat
  let diff := (x.toNat-y.toNat)+(y.toNat-x.toNat)
  have fields (op : Alu) :
      let u := compared vector op w x.toNat y.toNat
      let d := op.minus x.toNat y.toNat
      u (if vector then 12 else 13) = op.mask (w (accReg .linf vector)) 255 ∧
      u (if vector then 13 else 14) = op.minus (magnitude op d) (sign d) := by
    cases vector <;> exact ⟨rfl, rfl⟩
  have old : t (if vector then 12 else 13) = acc := by
    have eq : rv.mask (w (accReg .linf vector)) 255 = acc := by
      rw [total]
      exact (Nat.and_two_pow_sub_one_eq_mod acc 8).trans (Nat.mod_eq_of_lt (by omega))
    exact (fields rv).1.trans eq
  have new : t (if vector then 13 else 14) = diff := by
    exact (fields rv).2.trans (absolute x y).1
  have pos : 0 < (if vector then 9 else 8) := by split <;> decide
  have test : Link.AtPC text domain s (fuel + (if vector then 9 else 8))
      (start + (if acc < diff then (if vector then 531 else 626)
        else (if vector then 543 else 636))) t m := by
    apply hit.then_segment image pos
    rw [code.compare]
    apply pairLoads.run left right
    dsimp only
    unfold t at old new
    rw [old, new]
    by_cases lt : acc < diff <;> simp only [lt, ↓reduceIte] <;> exact .tail _ _ _ _
  have step : 0 < (if vector then 2 else 1) := by split <;> decide
  change Stepped _ _ _ _ _ _ _ _ (max acc diff)
  by_cases lt : acc < diff
  · rw [if_pos lt] at test
    rw [Nat.max_eq_right (Nat.le_of_lt lt)]
    exact ⟨_, _, applied (x := x) (y := y) total small false,
      test.then_tail image step (code.move vector rv _)⟩
  rw [if_neg lt] at test
  rw [Nat.max_eq_left (Nat.le_of_not_gt lt)]
  have saved := test.then_tail image (by decide) (code.retain vector rv _)
  exact ⟨_, _, applied (x := x) (y := y) total small true,
    saved.then_tail image step (code.move vector rv _)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
