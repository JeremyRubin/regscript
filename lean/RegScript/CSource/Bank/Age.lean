import RegScript.CSourceDeclaredBankOps

namespace RegScript.CSource.DeclaredBankOps
open ReleaseMachine VM

/-- Use the C widths for deque_age. The byte comparisons use the exact
promoted values. The expressions with unsigned constants evaluate in
32 bits before assignment to the 64-bit result. -/
def wordAge (ord : Option UInt8) (operand : UInt8) (extended : UInt32) : Op UInt64 := do
  let n := operand.toNat
  if n < 64 then return operand.toUInt64
  if 240 ≤ n ∧ n ≤ 247 then
    return (64 + (operand.toUInt32 - 240) + 8 * extended.toUInt8.toUInt32).toUInt64
  if n = 255 then return extended.toUInt64
  if 192 ≤ n ∧ n < 207 then
    let word ← MemoryServices.source (ord.map UInt8.toNat) (n-192).toUInt8
    guard (word.length = 8)
    return WordBytes.read word true
  let i := (← liftM ord).toUInt32
  let x := operand.toUInt32
  if n < 128 then return (x - 64 + i).toUInt64
  if n < 192 then
    guard (i ≤ x - 128)
    return (x - 128 - i).toUInt64
  guard (208 ≤ n ∧ n < 240)
  return (x - 208 + 2 * i).toUInt64

private theorem register (ord : Option Nat) (sel : UInt8) :
    UInt64.toNat <$> (do
      let word ← MemoryServices.source ord sel
      guard (word.length = 8)
      return WordBytes.read word true : Op UInt64) =
    (do
      let word ← ReleaseMachine.source ord sel
      guard (word.length = 8)
      return unsigned word.reverse : Op Nat) := by
  rw [← bind_pure_comp, MemoryServices.source_eq, bind_assoc]
  congr 1
  funext word
  by_cases len : word.length = 8
  · have fits := unsigned_lt word.reverse
    rw [List.length_reverse, len] at fits
    simp [guard,len,WordBytes.read_eq,UInt64.toNat_ofNat_of_lt' fits]
  · simp [guard,len,failure]; rfl

theorem word_age (ord : Option UInt8) (operand : UInt8) (extended : UInt32) :
    UInt64.toNat <$> wordAge ord operand extended =
      age (ord.map UInt8.toNat) operand extended.toNat := by
  rw [age_eq]
  simp only [wordAge, bankAge]
  split
  · simp
  split
  · have enough : (240 : UInt32) ≤ operand.toUInt32 := by
      simp [UInt32.le_iff_toNat_le]; omega
    rw [← bind_pure_comp, pure_bind, UInt32.toNat_toUInt64, UInt32.toNat_add, UInt32.toNat_add,
      UInt32.toNat_sub_of_le _ _ enough, UInt32.toNat_mul, UInt8.toNat_toUInt32, UInt8.toNat_toUInt32]
    simp [UInt32.toNat_toUInt8]
    congr 1
    exact Nat.mod_eq_of_lt (by omega)
  split
  · simp
  split
  · exact register _ _
  cases ord with
  | none => rfl
  | some i =>
    have lifted {α : Type} (v : α) : (liftM (some v) : Op α) = pure v := rfl
    simp only [Option.map_some, lifted, pure_bind]
    have byte := i.toNat_lt
    have input := operand.toNat_lt
    split
    · have enough : (64 : UInt32) ≤ operand.toUInt32 := by
        simp [UInt32.le_iff_toNat_le]; omega
      rw [← bind_pure_comp, pure_bind, UInt32.toNat_toUInt64, UInt32.toNat_add,
        UInt32.toNat_sub_of_le _ _ enough, UInt8.toNat_toUInt32, UInt8.toNat_toUInt32,
        show (64 : UInt32).toNat = 64 from rfl,
        Nat.mod_eq_of_lt (by omega : operand.toNat - 64 + i.toNat < 2^32)]
    split
    · have enough : (128 : UInt32) ≤ operand.toUInt32 := by
        simp [UInt32.le_iff_toNat_le]; omega
      have ok : i.toUInt32 ≤ operand.toUInt32 - 128 ↔ i.toNat ≤ operand.toNat - 128 := by
        simp [UInt32.le_iff_toNat_le,UInt32.toNat_sub_of_le _ _ enough]
      by_cases live : i.toUInt32 ≤ operand.toUInt32 - 128
      · simp only [guard,live,ok.mp live,↓reduceIte,pure_bind]
        rw [← bind_pure_comp, pure_bind, UInt32.toNat_toUInt64, UInt32.toNat_sub_of_le _ _ live,
          UInt32.toNat_sub_of_le _ _ enough, UInt8.toNat_toUInt32, UInt8.toNat_toUInt32]
        rfl
      · simp [guard,live,mt ok.mpr live,failure]; rfl
    by_cases valid : 208 ≤ operand.toNat ∧ operand.toNat < 240
    · have enough : (208 : UInt32) ≤ operand.toUInt32 := by
        simp [UInt32.le_iff_toNat_le]; omega
      simp only [guard,valid,true_and,↓reduceIte,pure_bind]
      rw [← bind_pure_comp, pure_bind, UInt32.toNat_toUInt64, UInt32.toNat_add,
        UInt32.toNat_sub_of_le _ _ enough, UInt32.toNat_mul, UInt8.toNat_toUInt32, UInt8.toNat_toUInt32,
        show (208 : UInt32).toNat = 208 from rfl, show (2 : UInt32).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega : 2 * i.toNat < 2^32),
        Nat.mod_eq_of_lt (by omega : operand.toNat - 208 + 2*i.toNat < 2^32)]
    · simp [guard,valid,failure]; rfl

end RegScript.CSource.DeclaredBankOps
