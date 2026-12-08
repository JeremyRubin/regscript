import RegScript.CPolicyArithmetic
import RegScript.SLHFields

namespace RegScript.VM.CPolicyWord
open PolicyNumber CPolicyArithmetic

@[export regscript_policy_append_digit]
def appendDigit (w : UInt64) (b : UInt8) : UInt64 := w * 256 + b.toUInt64

@[export regscript_policy_word_fits]
def fits (negative : Bool) (m : UInt64) : Bool :=
  if negative then m ≤ 0x8000000000000000 else m < 0x8000000000000000

@[export regscript_policy_finish_word]
def finishWord (negative : Bool) (m : UInt64) : UInt64 := if negative then 0 - m else m

/-- The top digit carries a sign bit. A ninth byte may only carry the sign. -/
def decodeBits (bytes : Bytes) : Option UInt64 :=
  if bytes.length ≤ 9 then
    match bytes.reverse with
    | [] => some 0
    | top :: rest =>
      let digit := top % 128
      if rest.length < 8 ∨ digit = 0 then
        let m := rest.foldl appendDigit digit.toUInt64
        let negative := top ≥ 128
        if fits negative m then some (finishWord negative m) else none
      else none
  else none

private theorem int64_view (bs : Bytes) :
    int64 bs = if bs.length ≤ 9 then
      (if -(2^63) ≤ decode bs ∧ decode bs < 2^63 then some (decode bs) else none)
      else none := by
  by_cases n : bs.length ≤ 9 <;> simp [int64, n, guard, failure, Alternative.failure]
  split <;> rfl

private theorem fold_digits (xs : Bytes) (acc : Nat) :
    xs.foldl appendDigit (UInt64.ofNat acc) =
      UInt64.ofNat (xs.foldl (fun n b => n * 256 + b.toNat) acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.foldl_cons]
    have step : appendDigit (UInt64.ofNat acc) b = UInt64.ofNat (acc * 256 + b.toNat) := by
      apply UInt64.toNat.inj
      simp [appendDigit, UInt64.toNat_add, UInt64.toNat_mul, Nat.add_mod, Nat.mul_mod]
    rw [step, ih]

private theorem finish_correct (negative : Bool) (m : UInt64) :
    (if fits negative m then some (signed (finishWord negative m)) else none) =
    (let v := if negative then -(m.toNat : Int) else (m.toNat : Int)
     if -(2^63) ≤ v ∧ v < 2^63 then some v else none) := by
  have h := m.toNat_lt
  cases negative <;>
    simp [fits, finishWord, signed, UInt64.size, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] <;>
    split <;> split <;> simp_all <;> omega

theorem decode_eq (bytes : Bytes) : int64 bytes = (decodeBits bytes).map signed := by
  rw [int64_view]
  by_cases len : bytes.length ≤ 9
  · cases rev : bytes.reverse with
    | nil =>
      have h : bytes = [] := by simpa using congrArg List.reverse rev
      subst bytes
      decide +kernel
    | cons top rest =>
      let digit := top % 128
      let mag := unsigned (digit :: rest)
      have n : rest.length < 9 := by
        have eq := congrArg List.length rev
        simp at eq
        omega
      have dt : digit.toNat = top.toNat % 128 := by simp [digit, UInt8.toNat_mod]
      have spec : rest.foldl (fun n b => n*256+b.toNat) (top.toNat % 128) = mag := by
        change _ = rest.foldl _ (0 * 256 + digit.toNat)
        simp [dt]
      have fold : rest.foldl appendDigit digit.toUInt64 = UInt64.ofNat mag := by
        have cast : digit.toUInt64 = UInt64.ofNat digit.toNat := by
          apply UInt64.toNat.inj
          simp
        rw [cast, fold_digits, dt, spec]
      by_cases topFit : rest.length < 8 ∨ digit = 0
      · have fit : mag < 2^64 := by
          rcases topFit with size | zero
          · exact Nat.lt_of_lt_of_le (unsigned_lt _) (Nat.pow_le_pow_right (by decide) (by simp; omega : (digit :: rest).length ≤ 8))
          · simpa [mag, unsigned_cons, zero] using Nat.lt_of_lt_of_le (unsigned_lt rest)
              (Nat.pow_le_pow_right (by decide) (by omega : rest.length ≤ 8) : 256^rest.length ≤ 256^8)
        have f := finish_correct (decide (top ≥ 128)) (UInt64.ofNat mag)
        rw [UInt64.toNat_ofNat_of_lt' fit] at f
        simp only [len, if_pos, decode, decodeBits, rev, spec]
        change _ = Option.map signed (if rest.length < 8 ∨ digit = 0 then _ else none)
        rw [if_pos topFit]
        change _ = Option.map signed (if fits (decide (128 ≤ top)) (rest.foldl appendDigit digit.toUInt64)
          then some (finishWord (decide (128 ≤ top)) (rest.foldl appendDigit digit.toUInt64)) else none)
        rw [fold]
        have sign : (128 ≤ top) ↔ top.toNat ≥ 128 := UInt8.le_iff_toNat_le
        by_cases neg : 128 ≤ top <;> by_cases ok : fits (decide (128 ≤ top)) (UInt64.ofNat mag) <;>
          simp [neg, ← sign] at f ⊢ <;> exact f.symm
      · have size : rest.length = 8 := by omega
        have d : digit ≠ 0 := fun z => topFit (Or.inr z)
        have pos : 1 ≤ digit.toNat := by
          have h : digit.toNat ≠ 0 := fun h => d (UInt8.toNat.inj h)
          omega
        have big : 2^64 ≤ mag := by
          simp [mag, unsigned_cons, size]
          omega
        simp only [len, if_pos, decode, decodeBits, rev, spec]
        change _ = Option.map signed (if rest.length < 8 ∨ digit = 0 then _ else none)
        rw [if_neg topFit]
        split <;> split <;> simp_all <;> omega
  · simp [decodeBits, len]

end RegScript.VM.CPolicyWord
