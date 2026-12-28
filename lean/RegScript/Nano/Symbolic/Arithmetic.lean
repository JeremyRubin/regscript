import RegScript.Nano.Symbolic.Number
import RegScript.ReleaseProduct

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide

def minus (x y : BVExpr w) : BVExpr w :=
  .bin (.bin x .add (.un .not y)) .add (.const 1)

theorem minus_eq (env : BVExpr.Assignment) (x y : BVExpr w) :
    (minus x y).eval env = x.eval env - y.eval env := by
  change (x.eval env + ~~~(y.eval env)) + 1 = _
  rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
  rfl

def arithmetic (os : List Nat) (op : UInt8) (dst : Nat) : Handler :=
  readNumber os fun x => readNumber os fun y =>
    match op with
    | 4 => writeWord dst (.bin x .add y)
    | 5 => writeWord dst (minus x y)
    | 6 => writeTruth dst (.literal (.bin x .eq y))
    | 7 => writeTruth dst (.literal (.bin x .ult y))
    | _ => fun _ _ => .reject

theorem arithmetic_eq (env : BVExpr.Assignment) (ctx : VM.Context)
    (os : List Nat) (op : UInt8) (dst : Nat) :
    Correct env ctx (arithmetic os op dst)
      (ReleaseWords.arithmetic (ReleaseMachine.effects os.head?) op dst) := by
  unfold arithmetic ReleaseWords.arithmetic
  refine readNumber_eq os fun x => readNumber_eq os fun y => ?_
  split
  · have result := writeWord_eq (env := env) (ctx := ctx) dst (.bin x .add y)
    simp only [value64, UInt64.toNat_ofBitVec, BVExpr.eval_bin, BVBinOp.eval_add,
      BitVec.toNat_add] at result
    rw [← CSource.ReleaseArithmetic.word_mod]
    exact result
  · have result := writeWord_eq (env := env) (ctx := ctx) dst (minus x y)
    unfold value64 at result
    rw [minus_eq] at result
    exact result
  · apply writeTruth_eq
    change (x.eval env == y.eval env) = (value64 env x == value64 env y)
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toBitVec_inj]
    rfl
  · apply writeTruth_eq
    change (x.eval env).ult (y.eval env) = decide (value64 env x < value64 env y)
    rw [Bool.eq_iff_iff, BitVec.ult_iff_toNat_lt, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
    rfl
  · split <;> try contradiction
    intro args s t _
    exact .none

end RegScript.NanoBase.Symbolic.Frame
