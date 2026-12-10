import RegScript.Transaction

namespace RegScript.Native
open Host

/-- Cap each serialized field before summing four arbitrary size_t lengths. -/
private def fieldSize (n : UInt64) : UInt64 :=
  if n > 4000000 then 4000001 else n + (if n < 253 then 1 else if n < 65536 then 3 else 5)

@[export regscript_envelope_budget]
def envelopeBudget (stream program control annex : UInt64) (hasAnnex : Bool) : UInt32 :=
  let total := 1 + fieldSize stream + fieldSize program + fieldSize control +
    (if hasAnnex then fieldSize annex else 0)
  if total ≤ 4000000 then workBudget32 total.toUInt32 else 0

private def serialized (n : Nat) := (compact n).length + n

private theorem fieldSize_correct (n : UInt64) :
    (fieldSize n).toNat = if n.toNat > 4000000 then 4000001 else serialized n.toNat := by
  simp only [fieldSize, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
  split
  · simp_all
  · rename_i h
    have small : n.toNat < 4294967296 := by omega
    simp only [serialized, compact, le, UInt64.toNat_add, small, if_true]
    split
    · simp_all; omega
    · split <;> simp_all <;> omega

private theorem fieldSize_le (n : UInt64) : (fieldSize n).toNat ≤ 4000005 := by
  unfold fieldSize
  simp only [UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
  repeat
    first | split | (solve | simp [UInt64.toNat_add] <;> omega)

private theorem envelopeBudget_nat (s p c a : UInt64) (annex : Bool) :
    (envelopeBudget s p c a annex).toNat =
      let total := 1 + serialized s.toNat + serialized p.toNat + serialized c.toNat +
        (if annex then serialized a.toNat else 0)
      if total ≤ 4000000 then workBudget total else 0 := by
  have hs := fieldSize_le s
  have hp := fieldSize_le p
  have hc := fieldSize_le c
  have ha := fieldSize_le a
  have exactSum : (1 + fieldSize s + fieldSize p + fieldSize c +
      (if annex then fieldSize a else 0) : UInt64).toNat =
      1 + (fieldSize s).toNat + (fieldSize p).toNat + (fieldSize c).toNat +
        (if annex then (fieldSize a).toNat else 0) := by
    cases annex <;> simp only [Bool.false_eq_true, if_false, if_true, UInt64.toNat_add,
      UInt64.reduceToNat] <;> omega
  simp only [envelopeBudget, UInt64.le_iff_toNat_le, exactSum, UInt64.reduceToNat]
  have size (n : UInt64) : (fieldSize n).toNat = serialized n.toNat ∨
      (4000000 < (fieldSize n).toNat ∧ 4000000 < serialized n.toNat) := by
    rw [fieldSize_correct]
    split
    · right
      have : n.toNat ≤ serialized n.toNat := Nat.le_add_left _ _
      omega
    · exact Or.inl rfl
  cases annex <;> simp only [Bool.false_eq_true, if_false, if_true, Nat.add_zero] at *
  all_goals
    split <;> split <;> simp only [workBudget, workBudget32, UInt32.toNat_add, UInt32.toNat_mul, UInt64.toNat_toUInt32, exactSum,
      UInt32.reduceToNat]
    all_goals have := size s; have := size p; have := size c; have := size a; omega

/-- The scalar exported to the C proof returns the exact witness-funded work
balance, or zero when the complete serialized register envelope is too large. -/
theorem envelopeBudget_correct (stream program control : Bytes) (annex : Option Bytes)
    (s p c a : UInt64) (hs : s.toNat = stream.length) (hp : p.toNat = program.length)
    (hc : c.toNat = control.length) (ha : ∀ data, annex = some data → a.toNat = data.length) :
    (envelopeBudget s p c a annex.isSome).toNat =
      let size := witnessSize ([stream, program, control] ++ annex.toList)
      if size ≤ 4000000 then workBudget size else 0 := by
  rw [envelopeBudget_nat]
  cases annex with
  | none => simp [witnessSize, serialized, hs, hp, hc, Nat.add_assoc, compact, le]
  | some data => simp [witnessSize, serialized, hs, hp, hc, ha data rfl, Nat.add_assoc, compact, le]

end RegScript.Native
