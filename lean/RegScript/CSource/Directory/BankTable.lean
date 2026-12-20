import RegScript.BankPlan
import RegScript.CSource.Directory.Placement

namespace RegScript.ReleaseDirectory
open RestrictedC.Verifier.Batch (InitialCount)
open CSource

/-- The C division guard checks the product before multiplying it. An
accepted prefix keeps every intermediate offset and product below 2³². -/
private theorem nativeBank_eq (used code cap : Nat) (array : Bool) (hu : used ≤ 520000) :
    DequeBanks.plan.bank used code cap array = placeBank used code cap array := by
  have input : (code ≠ 0 ∧ code ≤ 2*520 ∧ cap ≠ 0) ↔
      (0 < code ∧ code ≤ 1040 ∧ 0 < cap) := by omega
  rw [DequeBanks.fields]
  unfold placeBank
  simp only [DequeBanks.Plan.bank, input]
  by_cases valid : 0 < code ∧ code ≤ 1040 ∧ 0 < cap
  · by_cases fixed : code ≤ 520
    · have neg : ¬ code > 520 := by omega
      have bound : cap ≤ (520000-used)/code ↔ used + cap*code ≤ 520000 := by
        rw [Nat.le_div_iff_mul_le valid.1]; omega
      cases array <;> simp [guard, valid, fixed, neg, bound, DequeBanks.Plan.initial,
        InitialCount.value, Nat.ne_of_gt valid.2.2]
    · have var : code > 520 := by omega
      have bound : cap ≤ (520000-used)/(code-520+2) ↔ used + cap*(code-520+2) ≤ 520000 := by
        rw [Nat.le_div_iff_mul_le (by omega)]; omega
      cases array <;> simp [guard, valid, fixed, var, bound, DequeBanks.Plan.initial,
        InitialCount.value, Nat.ne_of_gt valid.2.2]
  · simp [guard, valid, failure]

theorem place_eq (used code cap : Nat) (hu : used ≤ 520000) :
    DequeBanks.make used code cap = place used code cap :=
  nativeBank_eq _ _ _ _ hu

private theorem bank_step_bound {used code cap : Nat} {b : Bank} (ok : place used code cap = some b) :
    used + cap*b.stride ≤ 520000 := by
  obtain ⟨off,capacity,admitted,_⟩ := place_ok ok
  simpa [Bank.endOffset,off,capacity,Nat.mul_comm] using admitted.2.2.2.2

theorem banks_eq (count used : Nat) (wire : Wire) (hu : used ≤ 520000) :
    bankTable Header.readU32 DequeBanks.make count used wire = bankTable Header.readU32 place count used wire := by
  induction count generalizing used wire with
  | zero => rfl
  | succ count ih =>
    unfold bankTable
    cases code : Header.readU32 wire with
    | none => rfl
    | some pair =>
      obtain ⟨n, rest⟩ := pair
      cases cap : Header.readU32 rest with
      | none => simp [cap]
      | some pair =>
        obtain ⟨c, tail⟩ := pair
        simp only [bind, Option.bind_some, cap, place_eq used n c hu]
        cases shape : place used n c with
        | none => rfl
        | some b =>
          simp only [Option.bind_some]
          rw [ih _ _ (bank_step_bound shape)]

end RegScript.ReleaseDirectory
