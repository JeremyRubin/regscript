import RegScript.Nano.Values.RowTruth

namespace RegScript.NanoBase.LogicRow
open Std.Tactic.BVDecide CompiledMerkle ValueProgram

inductive Op where
  | equal | and | or | truth | not

def binary : Op → Bool
  | .equal | .and | .or => true
  | .truth | .not => false

def test (k : Op) (x y : Row) : Bit :=
  match k with
  | .equal => RowTruth.equalRows x y
  | .and => band (RowTruth.truth x) (RowTruth.truth y)
  | .or => .bin (RowTruth.truth x) .or (RowTruth.truth y)
  | .truth => RowTruth.truth x
  | .not => .un .not (RowTruth.truth x)

def value (k : Op) (x y : Bytes) : Bool :=
  match k with
  | .equal => x==y
  | .and => scriptTruthy x && scriptTruthy y
  | .or => scriptTruthy x || scriptTruthy y
  | .truth => scriptTruthy x
  | .not => !(scriptTruthy x)

theorem test_eq (k : Op) (x y : Row) (a : BVExpr.Assignment)
    (hx : (read (x.eval a)).length≤520) (hy : (read (y.eval a)).length≤520) :
    flag a (test k x y)=value k (read (x.eval a)) (read (y.eval a)) := by
  have either (p q : Bit) : flag a (.bin p .or q)=(flag a p || flag a q) := by simp [flag]
  have neg (p : Bit) : flag a (.un .not p)=!(flag a p) := by simp [flag]
  cases k <;> simp only [test,value,RowTruth.equalRows_eq x y a hx hy,RowTruth.truth_eq x a hx,RowTruth.truth_eq y a hy,band_eq,either,neg]

end RegScript.NanoBase.LogicRow
