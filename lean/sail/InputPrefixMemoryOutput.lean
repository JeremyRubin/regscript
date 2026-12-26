import InputPrefixMemory

/-! The public receipt starts at zero and on rejection the balance store
  also writes zero. At these two steps even overlapping zero stores leave
  the receipt cleared. Intervening writes must preserve its bytes. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Verifier.Pooled

def ZeroReceipt (r : Registers) (m : RAM) : Prop :=
  r 16 ≠ 0 → ∀ k, r 16 ≤ k → k < r 16+20 → m k = 0

private theorem zeroStore (m : RAM) (n p k : Nat) :
    storeLE m n p 0 k = 0 ↔ m k = 0 ∨ p ≤ k ∧ k < p+n := by
  induction n generalizing p with
  | zero => simp [storeLE, show ¬ (p ≤ k ∧ k < p) by omega]
  | succ n ih =>
    simp only [storeLE]
    by_cases atStart : k = p
    · rw [if_pos atStart]
      exact iff_of_true rfl (Or.inr (by omega))
    rw [if_neg atStart, Nat.zero_div, ih]
    apply or_congr Iff.rfl
    omega

private theorem clearByte (m : RAM) (p k : Nat)
    (clear : m k = 0 ∨ (p ≠ 0 ∧ p ≤ k ∧ k < p+20)) :
    clearReceipt m p k = 0 := by
  unfold clearReceipt
  split
  · exact clear.resolve_right (by omega)
  by_cases old : m k = 0
  · simp only [zeroStore, old, true_or]
  simp only [zeroStore, old, false_or] at clear ⊢
  omega

theorem initial_output (m : RAM) (r : Registers) : ZeroReceipt r (initial m r) := by
  intro live k lo hi
  have cleared : clearReceipt m (r 16) k = 0 := clearByte _ _ _ (.inr ⟨live, lo, hi⟩)
  unfold initial resetWorkspace
  split
  · exact cleared
  exact (zeroStore ..).mpr (.inl cleared)

theorem initialized_output (m : RAM) (r : Registers) : ZeroReceipt r (initialized m r) := by
  intro live k lo hi
  have first : start m r k = 0 := clearByte _ _ _ (.inr ⟨live, lo, hi⟩)
  have localReceipt := clearByte (start m r) (frame r+4) k (.inl first)
  change resetWorkspace (clearReceipt (start m r) (frame r+4)) (r 10) k = 0
  unfold resetWorkspace
  split
  · exact localReceipt
  exact (zeroStore ..).mpr (.inl localReceipt)

variable {r : Registers} {m a : RAM}

theorem ZeroReceipt.keep (zero : ZeroReceipt r m)
    (same : r 16 ≠ 0 → ∀ k, r 16 ≤ k → k < r 16+20 → a k = m k) : ZeroReceipt r a :=
  fun live k lo hi => (same live k lo hi).trans (zero live k lo hi)

theorem ZeroReceipt.words (zero : ZeroReceipt r m) (live : r 16 ≠ 0) (i : Nat)
    (member : i ∈ [0,4,8,12,16]) : readLE m 4 (r 16 + i) = 0 := by
  have bound : i ≤ 16 := by simp at member; omega
  rw [read_same (other := fun _ => 0) _ _ (fun k lo hi => zero live k (by omega) (by omega))]
  rfl

theorem ZeroReceipt.failed (zero : ZeroReceipt r m) : ZeroReceipt r (updated r m 0) := by
  intro live k lo hi
  rw [updated, if_pos (Or.inr rfl), balance, if_pos rfl, zeroStore]
  exact .inl (zero live k lo hi)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
