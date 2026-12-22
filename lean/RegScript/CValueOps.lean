import RegScript.CValueFields

namespace RegScript.VM

@[export regscript_digits_shape]
def digitsShape (bytes : UInt16) (start width count : UInt8) : Bool :=
  1 ≤ width && width ≤ 8 && 1 ≤ count && count ≤ 64 &&
  start.toUInt16 + width.toUInt16 * count.toUInt16 ≤ bytes * 8

theorem digitsShape_correct (bytes : UInt16) (start width count : UInt8)
    (cell : bytes.toNat ≤ 520) :
    digitsShape bytes start width count =
      decide (1 ≤ width.toNat ∧ width.toNat ≤ 8 ∧ 1 ≤ count.toNat ∧ count.toNat ≤ 64 ∧
        start.toNat + width.toNat * count.toNat ≤ 8 * bytes.toNat) := by
  have high (n : UInt8) : n.toNat ≤ 255 := Nat.le_of_lt_succ n.toNat_lt
  have product : width.toNat * count.toNat ≤ 255 * 255 :=
    Nat.mul_le_mul (high width) (high count)
  have startLim := high start
  have a : width.toNat * count.toNat < 65536 := by omega
  have b : start.toNat + width.toNat * count.toNat < 65536 := by omega
  have c : bytes.toNat * 8 < 65536 := by omega
  simp [digitsShape, UInt8.le_iff_toNat_le, UInt16.le_iff_toNat_le, UInt16.toNat_mul,
    UInt16.toNat_add, a, b, c, Nat.mod_eq_of_lt, Bool.and_assoc, Nat.mul_comm 8]

/-- The handler receives its complete operand bytes after the common debit.
A failed lookup or destination write is propagated by the VM. -/
theorem digits_base (ctx : Context) (iteration : Option Nat) (header sel start width count : UInt8)
    (st : Machine) (source : Bytes) (bytes : UInt16)
    (op : header.toNat / 16 = 9) (lookup : st.source iteration sel = some source)
    (size : bytes.toNat = source.length) (cell : bytes.toNat ≤ 520) :
    base ctx 0 iteration header [sel,start,width,count] st = (do
      guard (digitsShape bytes start width count)
      let paid ← st.debit count.toNat
      paid.write (header.toNat % 16) ((List.range count.toNat).map (fun i =>
        UInt8.ofNat (field (unsigned source) (8 * source.length)
          (start.toNat + i * width.toNat) width.toNat)))) := by
  simp [base, op, lookup, digitsShape_correct _ _ _ _ cell, size, and_assoc]

@[export regscript_abs_term]
def absTerm (x pivot : UInt8) : UInt32 :=
  if pivot.toUInt32 ≤ x.toUInt32 then x.toUInt32 - pivot.toUInt32
  else pivot.toUInt32 - x.toUInt32

theorem absTerm_correct (x pivot : UInt8) :
    (absTerm x pivot).toNat = (x.toNat - pivot.toNat) + (pivot.toNat - x.toNat) := by
  by_cases h : pivot.toUInt32 ≤ x.toUInt32
  · rw [absTerm, if_pos h, UInt32.toNat_sub_of_le _ _ h]
    have le := UInt32.le_iff_toNat_le.mp h
    simp_all
  · have le : x.toUInt32 ≤ pivot.toUInt32 := Std.le_of_lt (Std.not_le.mp h)
    rw [absTerm, if_neg h, UInt32.toNat_sub_of_le _ _ le]
    have less := UInt32.le_iff_toNat_le.mp le
    simp_all

def absTotal (source : Bytes) (pivot : UInt8) : Nat :=
  source.foldl (fun sum b => sum + (absTerm b pivot).toNat) 0

theorem absTotal_append (source : Bytes) (b pivot : UInt8) :
    absTotal (source ++ [b]) pivot = absTotal source pivot + (absTerm b pivot).toNat := by
  simp [absTotal, List.foldl_append]

theorem absTotal_bound (source : Bytes) (pivot : UInt8) :
    absTotal source pivot ≤ 255 * source.length := by
  suffices h : ∀ (xs : Bytes) (acc : Nat),
      xs.foldl (fun s b => s + (absTerm b pivot).toNat) acc ≤ acc + 255 * xs.length by
    simpa [absTotal] using h source 0
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro acc
    have xSmall := x.toNat_lt
    have pivotSmall := pivot.toNat_lt
    have bound := ih (acc + (absTerm x pivot).toNat)
    rw [absTerm_correct] at bound
    simp only [List.foldl_cons, absTerm_correct, List.length_cons, Nat.mul_add] at *
    omega

theorem sumAbs_base (ctx : Context) (iteration : Option Nat) (header sel pivot out : UInt8)
    (st : Machine) (source : Bytes)
    (op : header.toNat / 16 = 10) (lookup : st.source iteration sel = some source) :
    base ctx 0 iteration header [sel,pivot,out] st = (do
      guard (source.length ≤ 64 && 1 ≤ out.toNat && out.toNat ≤ 8)
      let paid ← st.debit source.length
      let n := absTotal source pivot
      guard (n < 256 ^ out.toNat)
      paid.write (header.toNat % 16) (bigEndian n out.toNat)) := by
  simp [base, op, lookup, absTotal, absTerm_correct, Nat.add_assoc]

end RegScript.VM
