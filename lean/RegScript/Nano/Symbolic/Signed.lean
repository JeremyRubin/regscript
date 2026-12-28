import RegScript.Nano.Symbolic.Pack

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage VM.CPolicyWord

def foldDigits (v : Value) (acc : BVExpr 64) : BVExpr 64 :=
  v.foldl (fun x b => .bin (.bin x .mul (.const 256)) .add (.extract 0 64 b)) acc

theorem foldDigits_eq (env : BVExpr.Assignment) (v : Value) (acc : BVExpr 64) :
    value64 env (foldDigits v acc) = (readValue env v).foldl appendDigit (value64 env acc) := by
  induction v generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    rw [foldDigits, List.foldl_cons, ← foldDigits, ih]
    have widen : value64 env (.extract 0 64 b) = (byte env b).toUInt64 := by
      apply UInt64.toNat.inj
      simp only [value64, UInt64.toNat_ofBitVec, BVExpr.eval_extract, BitVec.extractLsb'_toNat,
        Nat.shiftRight_zero, UInt8.toNat_toUInt64]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (b.eval env).isLt (by decide))
    change (readValue env bs).foldl appendDigit
      (value64 env acc * 256 + value64 env (.extract 0 64 b)) = _
    rw [widen]
    rfl

def topDigit (top : ByteExpr) : BVExpr 64 := .extract 0 64 (.extract 0 7 top)

theorem topDigit_eq (env : BVExpr.Assignment) (top : ByteExpr) :
    value64 env (topDigit top) = (byte env top % 128).toUInt64 := by
  apply UInt64.toNat.inj
  simp only [value64, topDigit, UInt64.toNat_ofBitVec, BVExpr.eval_extract,
    BitVec.extractLsb'_toNat, Nat.shiftRight_zero, UInt8.toNat_toUInt64, UInt8.toNat_mod]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2^7)) (by decide))

def finishSigned (top : ByteExpr) (m : BVExpr 64) : Paths (BVExpr 64) :=
  .split (.literal (.bin top .ult (.const 128)))
    (.split (below m (2^63)) (.done m) .reject)
    (.split (below m (2^63+1)) (.done (minus (.const 0) m)) .reject)

theorem finishSigned_eq (env : BVExpr.Assignment) (top : ByteExpr) (m : BVExpr 64) :
    ((finishSigned top m).eval env).map (value64 env) =
      (let neg := decide (byte env top ≥ 128)
       if fits neg (value64 env m) then some (finishWord neg (value64 env m)) else none) := by
  have lt : (show Predicate from .literal (.bin top .ult (.const 128))).eval env = true ↔
      byte env top < 128 := by
    change (top.eval env).ult 128#8 = true ↔ _
    rw [BitVec.ult_iff_toNat_lt]; rfl
  have sub : value64 env (minus (.const 0) m) = 0 - value64 env m := by
    rw [value64, minus_eq]; rfl
  simp only [finishSigned, Paths.eval, lt, below_eq _ (2^63) (by decide),
    below_eq _ (2^63+1) (by decide), fits, finishWord, decide_eq_true_eq,
    UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
    show (0x8000000000000000 : UInt64).toNat = 2^63 from rfl]
  split
  · rename_i h
    simp only [if_neg (show ¬ byte env top ≥ 128 from UInt8.not_le.mpr h), decide_eq_true_eq]
    split <;> rfl
  · rename_i h
    simp only [if_pos (show byte env top ≥ 128 from UInt8.not_lt.mp h), decide_eq_true_eq,
      show ∀ n : Nat, n < 2^63+1 ↔ n ≤ 2^63 from fun _ => by omega]
    split <;> simp only [Option.map_some, sub, Option.map_none]

def decodeSigned (v : Value) : Paths (BVExpr 64) :=
  if v.length ≤ 9 then
    match v.reverse with
    | [] => .done (.const 0)
    | top::rest =>
      let d := topDigit top
      let out := finishSigned top (foldDigits rest d)
      if rest.length < 8 then out else .split (below d 1) out .reject
  else .reject

theorem decodeSigned_eq (env : BVExpr.Assignment) (v : Value) :
    ((decodeSigned v).eval env).map (value64 env) = decodeBits (readValue env v) := by
  simp only [decodeSigned, decodeBits, readValue, List.length_map, ← List.map_reverse]
  split
  · cases v.reverse with
    | nil => rfl
    | cons top rest =>
      have zero : (below (topDigit top) 1).eval env = true ↔ byte env top % 128 = 0 := by
        rw [below_eq _ _ (by decide), topDigit_eq, UInt8.toNat_toUInt64, ← UInt8.toNat_inj]
        change _ ↔ _ = 0
        omega
      simp only [List.map_cons, List.length_map]
      by_cases short : rest.length < 8
      · simp only [short, true_or, ↓reduceIte, finishSigned_eq, foldDigits_eq, topDigit_eq]
        rfl
      · simp only [short, false_or, ↓reduceIte, Paths.eval, zero]
        split
        · rw [finishSigned_eq, foldDigits_eq, topDigit_eq]; rfl
        · rfl
  · rfl

end RegScript.NanoBase.Symbolic.Frame
