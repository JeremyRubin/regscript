import Link.Effects
import RegScript.RVSpills

/-! Execute a list of spills against RAM and recover their saved words. -/
namespace RegScript.RV64.SailProof.Link

variable {domain : Nat → Prop} {exit : Exit} {t : Trace} {w : Registers} {m : RAM}
  {base size : Nat} {slots : List (Nat × Nat)}

theorem Reaches.save (room : base+size ≤ 2^64) (inside : ∀ x ∈ slots, x.2+8 ≤ size)
    (tail : Reaches domain t (applyStores (Spill.saves w base slots) m) exit) :
    Reaches domain (Spill.save rv w base t slots) m exit := by
  induction slots generalizing m with
  | nil => exact tail
  | cons x xs ih =>
    have bound := inside x List.mem_cons_self
    rw [Spill.save, show rv.plus base x.2 = base+x.2 from Nat.mod_eq_of_lt (by omega)]
    exact Reaches.store rfl (ih (m := storeLE m 8 (base+x.2) (w x.1))
      (fun y mem => inside y (List.mem_cons_of_mem _ mem)) tail)

theorem saved_words (fits : ∀ i, w i < 2^64) (inside : ∀ x ∈ slots, x.2+8 ≤ size)
    (order : slots.Pairwise (fun x y => y.2+8 ≤ x.2)) :
    ∀ x ∈ slots, readLE (applyStores (Spill.saves w base slots) m) 8 (base+x.2) = w x.1 := by
  have recover {xs : List (Nat × Nat)} {a : RAM}
      (ok : consistent (Spill.loads w base xs) a) (x) (mem : x ∈ xs) :
      readLE a 8 (base+x.2) = w x.1 := by
    induction xs with
    | nil => simp at mem
    | cons y ys ih =>
      rcases List.mem_cons.mp mem with eq | rest
      · exact eq.symm ▸ ok.1
      exact ih ok.2 rest
  exact recover (Spill.restore_fields (mem := m) fits inside order (fun _ _ _ => rfl))

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
