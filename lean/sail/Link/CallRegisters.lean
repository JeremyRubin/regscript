import Link.Image
import Link.Spills

/-! Only the 31 writable registers have values in a Sail state. Recover
the saved words using exactly those bounds even after a nested call. -/
namespace RegScript.RV64.SailProof.Link

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {fuel pc : Nat}
  {w : Registers} {m : RAM} {base size : Nat} {slots : List (Nat × Nat)}

theorem AtPC.fits (hit : AtPC text domain s fuel pc w m) (i : Nat) (live : 0 < i ∧ i < 32) :
    w i < 2^64 := by
  obtain ⟨_,_,ready,_⟩ := hit
  obtain ⟨word,eq,_⟩ := ready.gprs ⟨i-1,by omega⟩
  change word.toNat = w (i-1+1) at eq
  rw [Nat.sub_add_cancel live.1] at eq
  exact eq ▸ word.isLt

theorem AtPC.saved (hit : AtPC text domain s fuel pc w m)
    (live : ∀ x ∈ slots, 0 < x.1 ∧ x.1 < 32)
    (inside : ∀ x ∈ slots, x.2+8 ≤ size)
    (order : slots.Pairwise (fun x y => y.2+8 ≤ x.2)) :
    ∀ x ∈ slots, readLE (applyStores (Spill.saves w base slots) m) 8 (base+x.2) = w x.1 := by
  let words := fun i => w i % 2^64
  have eq (x) (present : x ∈ slots) : words x.1 = w x.1 :=
    Nat.mod_eq_of_lt (hit.fits _ (live x present))
  have same : Spill.saves words base slots = Spill.saves w base slots := by
    apply List.map_congr_left
    intro x present
    simp [eq x present]
  intro x present
  rw [← same, ← eq x present]
  exact saved_words (fun i => Nat.mod_lt _ (by decide : 0 < 2^64)) inside order x present

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
