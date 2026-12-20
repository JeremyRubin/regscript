import RegScript.CValueOps

namespace RegScript.CSource.BaseValue
open VM

/-- Serialize the low bytes from right to left and return the unconsumed word. -/
def uintLoop (shift : UInt64) : Nat → UInt64 → UInt64 × Bytes
  | 0, v => (v, [])
  | i+1, v =>
    let (rest, bytes) := uintLoop shift i (v >>> shift)
    (rest, bytes ++ [v.toUInt8])

theorem uintLoop_eq (width : Nat) (v : UInt64) :
    (uintLoop 8 width v).1.toNat = v.toNat / 256^width ∧
    (uintLoop 8 width v).2 = bigEndian v.toNat width := by
  induction width generalizing v with
  | zero => simp [uintLoop, bigEndian]
  | succ w ih =>
    obtain ⟨rem, bytes⟩ := ih (v >>> 8)
    simp only [uintLoop, rem, bytes, UInt64.toNat_shiftRight, UInt64.reduceToNat, Nat.reduceMod]
    constructor
    · simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    · simp only [bigEndian, List.range_succ_eq_map, List.reverse_cons, List.map_append,
        ← List.map_reverse, List.map_map, List.map_cons, Nat.mul_zero, Nat.shiftRight_zero,
        List.map_nil]
      congr 1
      apply List.map_congr_left
      intro i _
      simp [Nat.mul_succ, Nat.add_comm, Nat.shiftRight_add]

end RegScript.CSource.BaseValue
