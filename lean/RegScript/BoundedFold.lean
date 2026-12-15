module
import all Init.Data.Nat.Control

namespace RegScript

public theorem foldM_map (read : α → β) (step : α → Option α) (spec : β → Option β)
    (refine : ∀ s, (step s).map read = spec (read s)) (count : Nat) (s : α) :
    (count.foldM (fun _ _ => step) s).map read = count.foldM (fun _ _ => spec) (read s) := by
  have loop (k : Nat) (hk : k ≤ count) (v : α) :
      (Nat.foldM.loop count (fun _ _ => step) k hk v).map read =
        Nat.foldM.loop count (fun _ _ => spec) k hk (read v) := by
    induction k generalizing v with
    | zero => rfl
    | succ k rest =>
      simp only [Nat.foldM.loop]
      rw [← refine]
      cases h : step v <;> simp_all
  exact loop count (Nat.le_refl _) s

end RegScript
