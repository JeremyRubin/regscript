import ExecProductMulHigh

/-! Both packed product kinds run the same initial 22 instructions.
  Kind 12 reads two addends, while the other branch immediately
  enters the high-word writer. -/
namespace RegScript.RV64.SailProof.ProductOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {product fuel : Nat} {x y c d : UInt64}

private theorem fields (op : Alu) (w : Registers) :
    let t := carries op (limbs op w)
    t 20 = op.mul (w 10) (w 21) ∧ t 21 = upper op (w 21) (w 10) ∧ t 11 = op.plus 0 12 :=
  ⟨rfl, rfl, rfl⟩

private theorem kept (op : Alu) (w : Registers) (i : Nat) (away : i < 10 ∨ 15 < i)
    (lo : i ≠ 20) (hi : i ≠ 21) : carries op (limbs op w) i = w i := by
  have skip {j : Nat} (r : Registers) (v : Nat) (ne : i ≠ j) : put r j v i = r i := if_neg ne
  unfold carries limbs
  iterate 21 rw [skip _ _ (by omega)]

theorem ProductCode.run (code : ProductCode (loadLinked text 0) product)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (product+114) w m)
    (left : w 21 = x.toNat) (right : w 10 = y.toNat) :
    ∃ t, (∀ i, (i < 10 ∨ 15 < i) → i ≠ 20 → i ≠ 21 → t i = w i) ∧
      t 20 = x.toNat * y.toNat % 2^64 ∧ t 21 = x.toNat * y.toNat / 2^64 ∧
      Link.AtPC text domain s (fuel+22) (if w 19 = 12 then product+136 else product+228) t m := by
  obtain ⟨low, high, tag⟩ := fields rv w
  rw [left, right] at low high
  rw [upper.eq] at high
  refine ⟨_, kept rv w, low.trans (congrArg (· % 2^64) (Nat.mul_comm _ _)), high, ?_⟩
  have step := code.multiply rv w
  dsimp only at step
  rw [tag, show rv.plus 0 12 = 12 from rfl] at step
  simp only [ne_eq, ite_not] at step
  split <;> rename_i branch
  · rw [if_pos branch] at step
    exact hit.then_tail image (by decide) step
  rw [if_neg branch] at step
  exact hit.then_tail image (by decide) step

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ProductOp
