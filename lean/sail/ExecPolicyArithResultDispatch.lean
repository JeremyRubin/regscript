import ExecPolicyArithResultCode

/-! Use the signed guard and equality tests to enter
  the selected block with both numeric inputs still live. -/
namespace RegScript.RV64.SailProof.PolicyOp.Arith

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 125000

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel addr : Nat} {kind : UInt8} {x y : UInt64}

theorem Dispatch.run (code : Dispatch (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+825) w m)
    (frame : Frame domain v w pc m) (op : w 18 = kind.toNat) (simple : Simple kind) :
    ∃ t, Frame domain v t pc m ∧ t 8 = w 8 ∧ t 9 = w 9 ∧ t 20 = w 20 ∧ t 10 = w 10 ∧
      Link.AtPC text domain s (fuel+4) (policy+arm kind) t m := by
  let r := put w 11 5
  have left := code.numeric r
  have right := code.predicate r
  have branch := code.split w
  dsimp only at left right branch
  rw [show r 18 = kind.toNat from op] at left right
  rw [op] at branch
  have current : Frame domain v r pc m := frame.put _ _ (by decide)
  rcases simple with rfl | rfl | rfl | rfl
  · rw [if_neg (by decide)] at branch
    rw [if_neg (by decide)] at left
    exact ⟨_, current.put 11 4 (by decide), rfl,rfl,rfl,rfl,
      (hit.then_tail image (by decide) branch).then_tail image (by decide) left⟩
  · rw [if_neg (by decide)] at branch
    rw [if_pos (by decide)] at left
    exact ⟨_, current.put 11 4 (by decide), rfl,rfl,rfl,rfl,
      (hit.then_tail image (by decide) branch).then_tail image (by decide) left⟩
  · rw [if_pos (by decide)] at branch
    rw [if_neg (by decide)] at right
    exact ⟨_, current.put 11 6 (by decide), rfl,rfl,rfl,rfl,
      (hit.then_tail image (by decide) branch).then_tail image (by decide) right⟩
  rw [if_pos (by decide)] at branch
  rw [if_pos (by decide)] at right
  exact ⟨_, current.put 11 6 (by decide), rfl,rfl,rfl,rfl,
    (hit.then_tail image (by decide) branch).then_tail image (by decide) right⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arith
