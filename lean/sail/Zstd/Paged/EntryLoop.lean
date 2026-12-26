import Zstd.Paged.EntryState

/-! Planner initialization writes the page's own index as its last
    use, including the last partial page. The loop runs before decode. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {w v : Registers} {start fuel : Nat}

theorem PlanCode.indices (code : PlanCode (loadLinked text 0) start) (image : Link.Image text)
    (table : Table domain v) (cap : Capacity (v 14))
    (hit : Link.AtPC text domain s fuel (start+33) w m)
    (dst : w 8 = v 15) (zero : w 10 = 0) (count : w 11 = pages (v 14)) :
    ∃ k t a, (∀ i, i ≠ 8 → i ≠ 10 → t i = w i) ∧
      (∀ i, i < pages (v 14) → readLE a 2 (v 15+2 * i) = i) ∧
      (∀ i, (i < v 15 ∨ v 15+2*pages (v 14) ≤ i) → a i = m i) ∧
      Link.AtPC text domain s k (start+37) t a := by
  obtain ⟨pos, bound⟩ := cap.count
  have := table.room
  suffices loop : ∀ (left i n : Nat) (r : Registers) (z : RAM),
      i+left = pages (v 14) → 0 < left →
      r 8 = v 15+2 * i → r 10 = i → (∀ j, j ≠ 8 → j ≠ 10 → r j = w j) →
      (∀ j, j < i → readLE z 2 (v 15+2 * j) = j) →
      (∀ j, (j < v 15 ∨ v 15+2*pages (v 14) ≤ j) → z j = m j) →
      Link.AtPC text domain s n (start+33) r z →
      ∃ k t a, (∀ j, j ≠ 8 → j ≠ 10 → t j = w j) ∧
        (∀ j, j < pages (v 14) → readLE a 2 (v 15+2 * j) = j) ∧
        (∀ j, (j < v 15 ∨ v 15+2*pages (v 14) ≤ j) → a j = m j) ∧
        Link.AtPC text domain s k (start+37) t a by
    exact loop _ 0 fuel w m (Nat.zero_add _) pos dst zero (fun _ _ _ => rfl)
      (fun _ lt => by omega) (fun _ _ => rfl) hit
  intro left
  induction left with
  | zero => intro i n r z _ bad; omega
  | succ left ih =>
    intro i n r z remain _ ptr index keep earlier outside run
    let t := put (put r 10 (i+1)) 8 (v 15+2*(i+1))
    let a := storeLE z 2 (v 15+2 * i) i
    have step : Link.AtPC text domain s (n+4)
        (if pages (v 14) ≠ i+1 then start+33 else start+37) t a := by
      apply run.then_segment image (k := 4) (by decide)
      rw [code.step, ptr, index, keep 11 (by decide) (by decide), count,
        show rv.plus (v 15+2 * i) 0 = v 15+2 * i from Nat.mod_eq_of_lt (by omega),
        show rv.half i = i from Nat.mod_eq_of_lt (by omega),
        show rv.plus i 1 = i+1 from Nat.mod_eq_of_lt (by omega),
        show rv.plus (v 15+2 * i) 2 = v 15+2*(i+1) by
          exact (Nat.mod_eq_of_lt (by omega : v 15+2 * i+2 < 2^64)).trans (by omega)]
      apply Link.Reaches.store rfl
      split <;> exact Link.Reaches.tail _ _ _ _
    have fixed : ∀ j, j ≠ 8 → j ≠ 10 → t j = w j := by
      intro j a b
      simp only [t, put, a, b, ↓reduceIte, keep j a b]
    have longer : ∀ j, j < i+1 → readLE a 2 (v 15+2 * j) = j := by
      intro j lt
      by_cases eq : j = i
      · subst j
        exact read_store _ _ _ _ (by omega)
      refine Eq.trans (read_same _ _ ?_) (earlier j (by omega))
      exact fun k lo hi => store_outside _ _ _ _ _ (by omega)
    have untouched : ∀ j, (j < v 15 ∨ v 15+2*pages (v 14) ≤ j) → a j = m j := by
      intro j far
      exact (store_outside _ _ _ _ _ (by omega)).trans (outside j far)
    split at step
    · exact ih (i+1) _ _ _ (by omega) (by omega) rfl rfl fixed longer untouched step
    exact ⟨_, t, a, fixed, fun j lt => longer j (by omega), untouched, step⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
