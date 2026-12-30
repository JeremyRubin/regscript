import Verifier

/-! The compiler forms a signed byte difference in a register and
    uses its sign mask to select the magnitude. L1 folds the final
    subtraction into the word accumulator in two different orders. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def sign (d : Nat) := srai d 63

def magnitude (op : Alu) (d : Nat) := op.xor d (sign d)

private theorem positive : ∀ n : Fin 256,
    sign n.val = 0 ∧ magnitude rv n.val = n.val := by decide +kernel

private theorem negative : ∀ n : Fin 255,
    let d := 2^64-1-n.val
    sign d = 2^64-1 ∧ magnitude rv d = n.val := by decide +kernel

/-- Both input bytes have been zero extended. The negative differences
    are exactly the last 255 words, including the all-ones word. -/
theorem difference (x y : UInt8) :
    let d := rv.minus x.toNat y.toNat
    let n := (x.toNat-y.toNat)+(y.toNat-x.toNat)
    (sign d = 0 ∧ magnitude rv d = n) ∨
    (sign d = 2^64-1 ∧ magnitude rv d + 1 = n) := by
  have := x.toNat_lt
  have := y.toNat_lt
  dsimp only
  change (sign (sub _ _) = _ ∧ magnitude rv (sub _ _) = _) ∨
    (sign (sub _ _) = _ ∧ magnitude rv (sub _ _) + 1 = _)
  unfold sub
  by_cases h : y.toNat ≤ x.toNat
  · left
    rw [show (x.toNat+2^64-y.toNat)%2^64 = x.toNat-y.toNat by omega,
      Nat.sub_eq_zero_of_le h, Nat.add_zero]
    exact positive ⟨_, by omega⟩
  right
  let t : Fin 255 := ⟨y.toNat-x.toNat-1, by omega⟩
  have eq : (x.toNat+2^64-y.toNat)%2^64 = 2^64-1-t.val := by unfold t; dsimp; omega
  rw [eq, (negative t).2]
  exact ⟨(negative t).1, by unfold t; dsimp; omega⟩

theorem absolute (x y : UInt8) :
    let d := rv.minus x.toNat y.toNat
    let n := (x.toNat-y.toNat)+(y.toNat-x.toNat)
    rv.minus (magnitude rv d) (sign d) = n ∧
    rv.subWord (magnitude rv d) (sign d) = n := by
  have := x.toNat_lt
  have := y.toNat_lt
  dsimp only
  rcases difference x y with ⟨mask, value⟩ | ⟨mask, value⟩ <;>
    rw [mask] <;> simp only [rv, subw, sub, sx] at * <;> split <;> omega

theorem accumulate (x y : UInt8) (acc : Nat) (small : acc ≤ 520*255) :
    let d := rv.minus x.toNat y.toNat
    let n := acc+((x.toNat-y.toNat)+(y.toNat-x.toNat))
    rv.subWord (magnitude rv d) (rv.subWord (sign d) acc) = n ∧
    rv.plus (rv.subWord acc (sign d)) (magnitude rv d) = n := by
  have := x.toNat_lt
  have := y.toNat_lt
  dsimp only
  rcases difference x y with ⟨mask, value⟩ | ⟨mask, value⟩ <;>
    rw [mask] <;> simp only [rv, subw, add, sx] at * <;>
    repeat' first | omega | split

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
