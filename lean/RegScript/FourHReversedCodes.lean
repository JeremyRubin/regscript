import RegScript.FourHNativeCopy
import RegScript.FourHQuickPrefix

namespace RegScript.FourHNative
open FourHQuickPrefix (reverse reverse_succ accumulate)

private def generatorCpp (width : Nat) :=
  "constexpr std::array<uint16_t, 1 << LOOKUP_BITS> reversed_codes() {\n    std::array<uint16_t, 1 << LOOKUP_BITS> result{};\n    for (unsigned int i = 1; i < result.size(); ++i)\n        result[i] = uint16_t(result[i / 2] / 2 + (i % 2) * " ++ toString (2^(width-1)) ++ ");\n    return result;\n}"

/-- Interpret the table initializer at its actual size. Each read of the
previous half-index is backed and was initialized in an earlier iteration. -/
elab "reversalWidth!" : term => do
  let body ← cppDeclaration "reversed_codes" (← Lean.getFileName)
  unless body == generatorCpp 9 do throwError "unexpected 4h bit reversal table generator"
  let dump ← cppAst "-ast-dump" "REVERSED_CODES" (← Lean.getFileName)
  unless dump.contains "field: Array size=512" && dump.contains "'reversed_codes'" do
    throwError "expected a 512-entry table initialized by reversed_codes"
  return Lean.mkNatLit 9

private def reverseTable (w x : Nat) : Nat :=
  if x = 0 then 0 else reverseTable w (x/2) / 2 + (x%2)*2^(w-1)
termination_by x
decreasing_by omega

private theorem reverse_more (n k x : Nat) :
    reverse (n+k) x / 2^k = reverse n x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, reverse_succ, Nat.pow_succ, Nat.mul_comm (2^k) 2, ← Nat.div_div_eq_div_mul]
    simp only [Nat.mul_add_div (by decide : 0 < 2),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2)), Nat.add_zero, ih]

private theorem reverse_zero (n : Nat) : reverse n 0 = 0 := by
  induction n <;> simp [reverse, *]

private theorem reverseTable_eq (w x : Nat) (pos : 0 < w) : reverseTable w x = reverse w x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [reverseTable]
    split
    · rename_i zero; simp [zero, reverse_zero]
    · rw [ih (x/2) (by omega)]
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
      have half := reverse_more n 1 (x/2)
      rw [show 2^1 = 2 by rfl] at half
      rw [half, reverse]
      simp [Nat.add_comm]

def reversedAt (i : Nat) := reverseTable reversalWidth! i

theorem reversedCode_eq (n x : Nat) (short : n ≤ 9) :
    reversedAt x >>> (9-n) = accumulate n x 0 := by
  rw [reversedAt, reverseTable_eq _ _ (by decide), FourHQuickPrefix.accumulate_eq, Nat.shiftRight_eq_div_pow]
  simpa [show n+(9-n) = 9 by omega] using reverse_more n (9-n) x

end RegScript.FourHNative
