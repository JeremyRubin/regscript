import RegScript.CSourceCharge
import RegScript.CSourceValueOperations
import RegScript.CSource.Policy.Load
import RegScript.CSource.Policy.Schnorr

namespace RegScript.CSource.PolicyWork
open VM Charge

/-- The two lengths are added in size_t before units rounds up. The
unary cases use the same result with b = 0. -/
theorem byte_price (abi : SizeABI) {a b : Nat} (ha : a ≤ 520) (hb : b ≤ 520) :
    a + b < 2^32 ∧
    spanUnits abi (a+b) PolicyBytes.rules.divisor = ByteValues.cost (a+b) ∧
    ByteValues.cost (a+b) ≤ 130 := by
  rw [PolicyBytes.tariff, ByteValues.cost_eq, spanUnits_eq_bounded _ _ (by omega)]
  unfold VM.units
  omega

/-- Bound the descriptor charge before calling the host, including
rejected descriptors. A valid domain is not a precondition. -/
theorem descriptor_price (abi : SizeABI) {w : Nat} (width : w ≤ Curves.loading.maxWidth) :
    let cfg := Curves.loading
    let limbs := spanUnits abi w 8
    let ticks := spanUnits abi (1 + cfg.fields*w) 8 + cfg.fieldFactor*limbs*limbs
    ticks = VM.units (1 + 6*w) + 4 * (VM.units w)^2 ∧ ticks ≤ 374 := by
  rw [Curves.loading_eq] at width ⊢
  dsimp only at width ⊢
  rw [spanUnits_eq_bounded abi w (by omega), spanUnits_eq_bounded abi _ (by omega)]
  constructor
  · rw [Nat.pow_two, Nat.mul_assoc]
  · have limbs : VM.units w ≤ 9 := by unfold VM.units; omega
    have cost := Nat.mul_le_mul (Nat.mul_le_mul_left 4 limbs) limbs
    unfold VM.units at *
    omega

/-- The signature handler calls units twice with different widths.
The two size_t interpretations must agree with the limb counts used
in the work estimates, including before a named price override. -/
theorem limb_counts (abi : SizeABI) {w : Nat} (width : w ≤ 66) :
    spanUnits abi w Curves.verify.limbWidth = VM.units w ∧
    spanUnits abi w Curves.verify.fixedLimbWidth = (w+3)/4 := by
  rw [Curves.verify_eq]
  constructor
  · exact spanUnits_eq abi w (by omega)
  · have four : ∀ i : Fin 67, spanUnits abi i.val 4 = (i.val+3)/4 := by
      cases abi <;> decide +kernel
    exact four ⟨w, Nat.lt_succ_of_le width⟩

end RegScript.CSource.PolicyWork
