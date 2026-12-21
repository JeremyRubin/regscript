import Lean.Data.RArray
import RegScript.Nano.Circuit.Circuit
import RegScript.SLHFields
import RegScript.Policy

namespace RegScript.NanoBase.DomainCircuit
open Std.Tactic.BVDecide

/-- The full cubic numerator, two added fields and the header byte
fit at this width for every field of at most `bytes` bytes. -/
def width (bytes : Nat) := 3 * (8*bytes + 9) + 2
private abbrev Slots := Fin 7 → Nat
private def word (bytes : Nat) (i : Fin 7) : BVExpr (width bytes) := .var i.val
private def input (bytes : Nat) (x : Slots) : BVExpr.Assignment :=
  Lean.RArray.ofFn (fun i : Fin 7 => BVExpr.PackedBitVec.mk (BitVec.ofNat (width bytes) (x i))) (by decide)

private theorem read_word (bytes : Nat) (xs : Slots) (i : Fin 7) :
    (word bytes i).eval (input bytes xs) = BitVec.ofNat (width bytes) (xs i) := by
  simp only [word, BVExpr.eval_var, input, BVExpr.Assignment.get]
  rw [Lean.RArray.get_ofFn _ (by decide : 0 < 7) i]
  simp

private def ult (a b : BVExpr w) : BVLogicalExpr := .literal (.bin a .ult b)
private def same (a b : BVExpr w) : BVLogicalExpr := .literal (.bin a .eq b)

def checkWith (bytes : Nat) (v : Fin 7 → BVExpr (width bytes)) : BVLogicalExpr :=
  let left := BVExpr.bin (.bin (v 4) .mul (v 4)) .umod (v 0)
  let right := BVExpr.bin (.bin (.bin (.bin (.bin (v 3) .mul (v 3)) .add (v 1)) .mul (v 3)) .add (v 2)) .umod (v 0)
  let tests := [ult (.const 0) (v 6), ult (.const 4) (v 0), same (.bin (v 0) .umod (.const 2)) (.const 1),
    ult (.const 1) (v 5), ult (v 1) (v 0), ult (v 2) (v 0), ult (v 3) (v 0), ult (v 4) (v 0)]
  tests.foldl (.gate .and) (same left right)

def check (bytes : Nat) := checkWith bytes (word bytes)

def slots (bytes : Nat) (fields : Bytes) : Slots := fun i =>
  if i.val = 6 then fields.head?.elim 256 UInt8.toNat
  else VM.unsigned ((fields.drop (i.val*bytes)).take bytes)

theorem slot_bound (bytes : Nat) (fields : Bytes) (i : Fin 7) :
    slots bytes fields i < 2^(8*bytes+9) := by
  have big : 256 < 2^(8*bytes+9) := Nat.lt_of_lt_of_le (by decide : 256 < 2^9)
    (Nat.pow_le_pow_right (by decide) (by omega))
  unfold slots
  split
  · cases fields with
    | nil => exact big
    | cons hd tl => exact Nat.lt_trans hd.toNat_lt big
  · have h := VM.unsigned_lt ((fields.drop (i.val*bytes)).take bytes)
    apply Nat.lt_of_lt_of_le h
    rw [show 256 = 2^8 by decide, ← Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    simp; omega

theorem checkWith_eval (bytes : Nat) (xs : Slots) (v : Fin 7 → BVExpr (width bytes)) (a : BVExpr.Assignment)
    (read : ∀ i,(v i).eval a=BitVec.ofNat (width bytes) (xs i))
    (bound : ∀ i, xs i < 2^(8*bytes+9)) :
    (checkWith bytes v).eval a =
      (((xs 4 * xs 4) % xs 0 == ((xs 3 * xs 3 + xs 1)*xs 3 + xs 2) % xs 0) &&
        0 < xs 6 && 4 < xs 0 && xs 0 % 2 == 1 && 1 < xs 5 &&
        xs 1 < xs 0 && xs 2 < xs 0 && xs 3 < xs 0 && xs 4 < xs 0) := by
  let base := 2^(8*bytes+9)
  have pos : 1 ≤ base := Nat.two_pow_pos _
  have big : 2^(width bytes) = (base*base*base)*4 := by
    rw [width, Nat.pow_add, Nat.mul_comm 3, Nat.pow_mul]
    simp [base, Nat.pow_succ]
  have cap (i : Fin 7) : xs i < 2^(width bytes) := by
    apply Nat.lt_of_lt_of_le (bound i)
    apply Nat.pow_le_pow_right (by decide); unfold width; omega
  have small (x : Nat) (h : x ≤ 4) : x < 2^(width bytes) := by
    exact Nat.lt_of_le_of_lt h (Nat.lt_of_lt_of_le (by decide : 4 < 2^3)
      (Nat.pow_le_pow_right (by decide) (by unfold width; omega)))
  have pair (i : Fin 7) : xs i * xs i ≤ base*base :=
    Nat.mul_le_mul (Nat.le_of_lt (bound i)) (Nat.le_of_lt (bound i))
  have limited (i : Fin 7) : xs i ≤ base := Nat.le_of_lt (bound i)
  have extra : base ≤ base*base := by simpa using Nat.mul_le_mul_left base pos
  have square : base*base ≤ base*base*base := by simpa using Nat.mul_le_mul_left (base*base) pos
  have endSmall : (xs 3 * xs 3 + xs 1) * xs 3 + xs 2 < 2^(width bytes) := by
    calc
      _ ≤ (base*base + base)*base + base := Nat.add_le_add
        (Nat.mul_le_mul (Nat.add_le_add (pair 3) (limited 1)) (limited 3)) (limited 2)
      _ < _ := by rw [Nat.add_mul, big]; omega
  have sqSmall : xs 4 * xs 4 < 2^(width bytes) := by
    have := pair 4
    rw [big]; omega
  simp only [checkWith, List.foldl_cons, List.foldl_nil, BVLogicalExpr.eval, BoolExpr.eval, Gate.eval,
    same, ult, BVPred.eval, BVBinPred.eval, BVExpr.eval_bin, BVExpr.eval_const, read, BVBinOp.eval]
  simp only [← BitVec.ofNat_mul, ← BitVec.ofNat_add, BitVec.ult]
  apply Bool.eq_iff_iff.mpr
  simp [Bool.and_eq_true, ← BitVec.toNat_inj, BitVec.toNat_umod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (cap _), Nat.mod_eq_of_lt endSmall, Nat.mod_eq_of_lt sqSmall,
    Nat.mod_eq_of_lt (small 0 (by decide)), Nat.mod_eq_of_lt (small 1 (by decide)),
    Nat.mod_eq_of_lt (small 2 (by decide)), Nat.mod_eq_of_lt (small 4 (by decide))]

def valid (bytes : Nat) (fields : Bytes) :=
  Circuit.predicate (check bytes) (input bytes (slots bytes fields))

private theorem ordered (p a b x y n : Nat) (header : Bool) :
    (((y*y)%p == ((x*x+a)*x+b)%p) && header && 4 < p && p%2 == 1 &&
      1 < n && a < p && b < p && x < p && y < p) =
    (header && 5 ≤ p && p%2 == 1 && 2 ≤ n && a < p && b < p && x < p && y < p &&
      y^2%p == (x^3 + a*x + b)%p) := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul]
  generalize (y*y%p == (x*x*x+a*x+b)%p) = eq
  cases eq <;> simp [Bool.and_assoc, show 4 < p ↔ 5 ≤ p by omega, show 1 < n ↔ 2 ≤ n by omega]

private theorem header_eq (bytes : Nat) (f : Bytes) :
    decide (0 < slots bytes f 6) = (f.head? != some 0) := by
  cases f with
  | nil => rfl
  | cons x xs =>
    change decide (0 < x.toNat) = (some x != some (0 : UInt8))
    by_cases h : x = 0
    · subst x; rfl
    · have nonzero : x.toNat ≠ 0 := fun eq => h (UInt8.toNat_inj.mp eq)
      have diff : (some x : Option UInt8) ≠ some 0 := fun eq => h (Option.some.inj eq)
      simp [Nat.pos_of_ne_zero nonzero, diff]

theorem fields_eq (bytes : Nat) (fields : Bytes) (v : Fin 7 → BVExpr (width bytes)) (a : BVExpr.Assignment)
    (read : ∀ i,(v i).eval a=BitVec.ofNat (width bytes) (slots bytes fields i)) :
    (checkWith bytes v).eval a=VM.validDomain bytes fields := by
  rw [checkWith_eval _ _ _ _ read (slot_bound _ _),header_eq]
  exact ordered _ _ _ _ _ _ _

theorem valid_eq : valid = VM.validDomain := by
  funext bytes fields
  unfold valid
  rw [Circuit.predicate_eq]
  exact fields_eq bytes fields _ _ (read_word bytes _)

end RegScript.NanoBase.DomainCircuit
