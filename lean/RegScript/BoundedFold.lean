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

private def iterate (step : α → Option α) : Nat → α → Option α
  | 0, x => some x
  | n+1, x => (step x).bind (iterate step n)

private theorem foldM_iterate (step : α → Option α) (count : Nat) (s : α) :
    count.foldM (fun _ _ => step) s = iterate step count s := by
  have loop (k : Nat) (fit : k ≤ count) (v : α) :
      Nat.foldM.loop count (fun _ _ => step) k fit v = iterate step k v := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih =>
      simp only [Nat.foldM.loop, iterate]
      cases run : step v <;> simp [ih]
  exact loop count (Nat.le_refl _) s

public theorem foldM_uniform_succ (step : α → Option α) (n : Nat) (s : α) :
    (n+1).foldM (fun _ _ => step) s = (step s).bind (n.foldM (fun _ _ => step)) := by
  rw [foldM_iterate, iterate]
  cases h : step s <;> simp [foldM_iterate]

end RegScript
