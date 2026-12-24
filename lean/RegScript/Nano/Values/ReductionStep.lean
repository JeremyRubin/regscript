import RegScript.Nano.Admission.HeaderFacts
import RegScript.ReleaseReduction

namespace RegScript.NanoBase.ReductionStep
open Std.Tactic.BVDecide ReleaseReduction

private def minus (x y : BVExpr w) := BVExpr.bin (.bin x .add (.un .not y)) .add (.const 1)

private def less (x y : BVExpr w) : BVExpr 1 :=
  let a : BVExpr (1+w) := .append (.const 0#1) x rfl
  let b : BVExpr (1+w) := .append (.const 0#1) y rfl
  .extract w 1 (minus a b)

private def distance (x y : BVExpr 8) : BVExpr 8 :=
  HeaderFacts.select (less x y) (minus y x) (minus x y)

private def population (v : BVExpr 8) : BVExpr 4 :=
  (List.range 8).foldr (fun i a => .bin (.extract 0 4 (.extract i 1 v)) .add a) (.const 0)

private def product (x y : BVExpr 8) : BVExpr 16 :=
  .bin (.extract 0 16 x) .mul (.extract 0 16 y)

def update (mode : Mode) (acc : BVExpr 32) (x y : BVExpr 8) : BVExpr 32 :=
  let d := distance x y
  match mode with
  | .l1 => .bin acc .add (.extract 0 32 d)
  | .l0 => .bin acc .add (.extract 0 32 (less (.const 0) d))
  | .l2sq => .bin acc .add (.extract 0 32 (product d d))
  | .linf => HeaderFacts.select (less acc (.extract 0 32 d)) (.extract 0 32 d) acc
  | .dot => .bin acc .add (.extract 0 32 (product x y))
  | .hamming => .bin acc .add (.extract 0 32 (population (.bin x .xor y)))

private theorem distance_eq (a : BVExpr.Assignment) (x y : BVExpr 8) :
    ((distance x y).eval a).toNat =
      ((x.eval a).toNat-(y.eval a).toNat)+((y.eval a).toNat-(x.eval a).toNat) := by
  have val : (distance x y).eval a =
      if x.eval a < y.eval a then y.eval a - x.eval a else x.eval a - y.eval a := by
    simp only [distance,HeaderFacts.select_eq,CompiledMerkle.flag,less,minus,
      BVExpr.eval_bin,BVExpr.eval_un,BVExpr.eval_extract,BVExpr.eval_append,BVExpr.eval_const,
      BVBinOp.eval_add,BVUnOp.eval_not]
    bv_decide
  rw [val]
  split
  · rename_i lt
    rw [BitVec.toNat_sub_of_le (Nat.le_of_lt lt)]
    change (x.eval a).toNat < (y.eval a).toNat at lt
    omega
  · rename_i ge
    change ¬ (x.eval a).toNat < (y.eval a).toNat at ge
    rw [BitVec.toNat_sub_of_le (Nat.le_of_not_gt ge)]
    omega

private theorem product_eq (a : BVExpr.Assignment) (x y : BVExpr 8) :
    ((product x y).eval a).toNat = (x.eval a).toNat * (y.eval a).toNat := by
  have hx : (x.eval a).toNat ≤ 255 := by have := (x.eval a).isLt; omega
  have hy : (y.eval a).toNat ≤ 255 := by have := (y.eval a).isLt; omega
  have := Nat.mul_le_mul hx hy
  simp only [product,BVExpr.eval_bin,BVExpr.eval_extract,BVBinOp.eval_mul,BitVec.toNat_mul,
    BitVec.extractLsb'_toNat,Nat.shiftRight_zero,
    Nat.mod_eq_of_lt (show (x.eval a).toNat < 2^16 by omega),
    Nat.mod_eq_of_lt (show (y.eval a).toNat < 2^16 by omega)]
  omega

private theorem pop_eq (a : BVExpr.Assignment) (v : BVExpr 8) :
    ((population v).eval a).toNat = ((List.range 8).filter (v.eval a).toNat.testBit).length := by
  unfold population
  have small : (List.range 8).length ≤ 8 := by simp
  generalize List.range 8 = is at *
  induction is with
  | nil => rfl
  | cons i is ih =>
    have bound := List.length_filter_le (v.eval a).toNat.testBit is
    rw [List.length_cons] at small
    have bit : (((v.eval a).extractLsb' i 1).extractLsb' 0 4).toNat =
        if (v.eval a).toNat.testBit i then 1 else 0 := by
      simp only [BitVec.extractLsb'_toNat,Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow,decide_eq_true_eq]
      split <;> omega
    simp only [List.foldr_cons,BVExpr.eval_bin,BVExpr.eval_extract,BVBinOp.eval_add,
      BitVec.toNat_add,bit,ih (by omega),List.filter_cons]
    split <;> simp <;> omega

private theorem nonzero (a : BVExpr.Assignment) (v : BVExpr 8) :
    ((less (.const 0) v).eval a).toNat = if (v.eval a).toNat = 0 then 0 else 1 := by
  have eq : (less (.const 0) v).eval a = if v.eval a = 0 then 0#1 else 1#1 := by
    simp only [less,minus,BVExpr.eval_bin,BVExpr.eval_un,BVExpr.eval_extract,BVExpr.eval_append,
      BVExpr.eval_const,BVBinOp.eval_add,BVUnOp.eval_not]
    bv_decide
  rw [eq]
  by_cases e : v.eval a = 0
  · simp [e]
  · have ne : (v.eval a).toNat ≠ 0 := fun h => e (BitVec.toNat_inj.mp h)
    rw [if_neg e,if_neg ne];rfl

private theorem less32 (a : BVExpr.Assignment) (x y : BVExpr 32) :
    CompiledMerkle.flag a (less x y) = decide ((x.eval a).toNat < (y.eval a).toNat) := by
  change _ = decide (x.eval a < y.eval a)
  simp only [CompiledMerkle.flag,less,minus,BVExpr.eval_bin,BVExpr.eval_un,BVExpr.eval_extract,
    BVExpr.eval_append,BVExpr.eval_const,BVBinOp.eval_add,BVUnOp.eval_not]
  bv_decide

private theorem wide (a : BVExpr.Assignment) (v : BVExpr n) (h : n ≤ 32) :
    ((v.extract 0 32).eval a).toNat = (v.eval a).toNat := by
  simp only [BVExpr.eval_extract,BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (v.eval a).isLt (Nat.pow_le_pow_right (by decide) h))

theorem update_eq (mode : Mode) (acc : BVExpr 32) (x y : BVExpr 8) (a : BVExpr.Assignment)
    (b c : UInt8) (hx : x.eval a = b.toBitVec) (hy : y.eval a = c.toBitVec)
    (fit : step mode (acc.eval a).toNat (b,c) < 2^32) :
    ((update mode acc x y).eval a).toNat = step mode (acc.eval a).toNat (b,c) := by
  have dx : (x.eval a).toNat = b.toNat := by rw [hx]; rfl
  have dy : (y.eval a).toNat = c.toNat := by rw [hy]; rfl
  have dist := distance_eq a x y
  rw [dx,dy] at dist
  have nz : (b.toNat-c.toNat)+(c.toNat-b.toNat) = 0 ↔ b.toNat = c.toNat := by omega
  cases mode with
  | linf =>
    simp only [update,HeaderFacts.select_eq,less32,wide _ _ (by decide : 8 ≤ 32),dist,
      decide_eq_true_eq,step]
    split
    · rw [wide _ _ (by decide : 8 ≤ 32),dist];omega
    · omega
  | _ =>
    rw [← Nat.mod_eq_of_lt fit]
    simp only [update,BVExpr.eval_bin,BVBinOp.eval_add,BitVec.toNat_add,wide _ _ (by decide : 8 ≤ 32),
      wide _ _ (by decide : 1 ≤ 32),wide _ _ (by decide : 16 ≤ 32),wide _ _ (by decide : 4 ≤ 32),
      product_eq,nonzero,pop_eq,BVBinOp.eval_xor,BitVec.toNat_xor,dist,nz,dx,dy,step]

end RegScript.NanoBase.ReductionStep
