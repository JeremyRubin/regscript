import RegScript.Nano.Symbolic.Arithmetic

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide

variable {env : BVExpr.Assignment} {ctx : VM.Context}

def storePair (lo hi : Nat) (x : BVExpr 128) : Handler :=
  lastStep fun s => write hi (encode 8 (.extract 64 64 x)).reverse s >>= write lo (encode 8 x).reverse

theorem storePair_eq (os : List Nat) (lo hi : Nat) (x : BVExpr 128) :
    Correct env ctx (storePair lo hi x)
      (ReleaseProduct.store (ReleaseMachine.effects os.head?) lo hi (x.eval env).toNat) := by
  unfold storePair ReleaseProduct.store
  apply lastStep_eq
  intro args s t h
  have high := write_eq hi (encode 8 (.extract 64 64 x)).reverse h
  have bound : (x.eval env).toNat / 2^64 < 2^64 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr (x.eval env).isLt
  rw [readValue, List.map_reverse, encode_eq, BVExpr.eval_extract, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt bound] at high
  have pair := Paths.bind_rel (f := write lo (encode 8 x).reverse)
    (g := fun u => (ReleaseMachine.write lo (ReleaseWords.word (x.eval env).toNat) u).map Prod.snd)
    (s := RepresentsCode env ctx args) high (by
      intro a b rel
      have low := write_eq lo (encode 8 x).reverse rel
      rw [readValue, List.map_reverse, encode_eq] at low
      exact low)
  simpa only [mapped, Option.bind_map, Function.comp_def, ReleaseWords.word, ReleaseMachine.effects] using pair

def extend (x : BVExpr 64) : BVExpr 128 := .extract 0 128 x

theorem extend_eq (x : BVExpr 64) :
    ((extend x).eval env).toNat = (value64 env x).toNat := by
  have bound := (x.eval env).isLt
  simp only [extend, BVExpr.eval_extract, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    Nat.mod_eq_of_lt (show (x.eval env).toNat < 2^128 by omega)]
  rfl

def mulAdd (a b c d : BVExpr 64) : BVExpr 128 :=
  .bin (.bin (.bin (extend a) .mul (extend b)) .add (extend c)) .add (extend d)

theorem mulAdd_eq (a b c d : BVExpr 64) :
    ((mulAdd a b c d).eval env).toNat =
      (value64 env a).toNat * (value64 env b).toNat + (value64 env c).toNat +
        (value64 env d).toNat := by
  have ha := (value64 env a).toNat_lt
  have hb := (value64 env b).toNat_lt
  have hc := (value64 env c).toNat_lt
  have hd := (value64 env d).toNat_lt
  have bound := Nat.mul_le_mul (show (value64 env a).toNat ≤ 2^64-1 by omega)
    (show (value64 env b).toNat ≤ 2^64-1 by omega)
  simp only [mulAdd, BVExpr.eval_bin, BVBinOp.eval_mul, BVBinOp.eval_add,
    BitVec.toNat_add, BitVec.toNat_mul, extend_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem mul_eq (a b : BVExpr 64) :
    (BVExpr.eval env (.bin (extend a) .mul (extend b))).toNat =
      (value64 env a).toNat * (value64 env b).toNat := by
  simp only [BVExpr.eval_bin, BVBinOp.eval_mul, BitVec.toNat_mul, extend_eq]
  exact Nat.mod_eq_of_lt (show _ < 2^64 * 2^64 from
    Nat.mul_lt_mul_of_lt_of_lt (value64 env a).toNat_lt (value64 env b).toNat_lt)

def productBody (os : List Nat) (kind : UInt8) (lo hi : Nat) : Handler :=
  charge (if kind = 12 then 2 else 1) <|
  readNumber os fun a => readNumber os fun b =>
  if kind = 12 then
    readNumber os fun c => readNumber os fun d => storePair lo hi (mulAdd a b c d)
  else storePair lo hi (.bin (extend a) .mul (extend b))

def product (os : List Nat) (kind : UInt8) (dst : Nat) : Handler :=
  if kind = 12 then
    nextByte fun hi => ensure (hi < 16) (productBody os kind dst hi.toNat)
  else productBody os kind dst (kind.toNat % 16)

theorem product_eq (os : List Nat) (kind : UInt8) (dst : Nat) :
    Correct env ctx (product os kind dst)
      (ReleaseProduct.execute (ReleaseMachine.effects os.head?) kind dst) := by
  simp only [product, productBody, ReleaseProduct.execute]
  split
  · refine nextByte_eq fun hi => ensure_eq _ fun _ => ?_
    simp only [pure_bind]
    apply charge_eq
    refine readNumber_eq os fun a => readNumber_eq os fun b =>
      readNumber_eq os fun c => readNumber_eq os fun d => ?_
    rw [← mulAdd_eq]
    exact storePair_eq os _ _ _
  · simp only [pure_bind]
    apply charge_eq
    refine readNumber_eq os fun a => readNumber_eq os fun b => ?_
    rw [← mul_eq]
    exact storePair_eq os _ _ _

end RegScript.NanoBase.Symbolic.Frame
