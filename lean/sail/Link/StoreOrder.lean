import Link.Effects

/-! Disjoint stores commute byte for byte. This lets two paths
  with different store orders share a single output memory. -/
namespace RegScript.RV64.SailProof.Link

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {m a : RAM} {p q n k x y i : Nat}

theorem store_inside (lo : p ≤ i) (hi : i < p+n) :
    storeLE a n p x i = storeLE m n p x i := by
  induction n generalizing p x with
  | zero => omega
  | succ n ih =>
    rw [storeLE, storeLE]
    dsimp only
    split
    · rfl
    exact ih (by omega) (by omega)

theorem store_order (m : RAM) (n p x k q y : Nat) (away : p+n ≤ q ∨ q+k ≤ p) :
    storeLE (storeLE m n p x) k q y = storeLE (storeLE m k q y) n p x := by
  funext i
  by_cases first : p ≤ i ∧ i < p+n
  · rw [store_outside _ k q _ _ (by omega)]
    exact store_inside first.1 first.2
  by_cases second : q ≤ i ∧ i < q+k
  · rw [store_outside _ n p _ _ (by omega)]
    exact store_inside second.1 second.2
  iterate 4 rw [store_outside _ _ _ _ _ (by omega)]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
