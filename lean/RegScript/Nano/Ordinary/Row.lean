import RegScript.Nano.Encoding.ByteALU
import RegScript.Nano.Arithmetic.Charge
import RegScript.Nano.Values.LogicRow

namespace RegScript.NanoBase.OrdinaryRow
open Std.Tactic.BVDecide ValueProgram VM.CPolicyBytes

inductive Op where
  | move | size | verify | bytes (k : Kind) | logic (k : LogicRow.Op)

def binary : Op → Bool
  | .bytes k => k.binary
  | .logic k => LogicRow.binary k
  | _ => false

def output (op : Op) (x y : Row) : Row :=
  match op with
  | .move => withPresence (.const 1) x
  | .verify => x
  | .size => ValueALU.word (.extract 0 64 (length x))
  | .bytes k => ValueBytes.output k x y
  | .logic k => ValueALU.boolean (LogicRow.test k x y)

def result (op : Op) (x y : Bytes) : Bytes :=
  match op with
  | .move | .verify => x
  | .size => ReleaseWords.word x.length
  | .bytes k => k.output x y
  | .logic k => ReleaseWords.predicate (LogicRow.value k x y)

theorem output_eq (op : Op) (x y : Row) (a : BVExpr.Assignment)
    (hx : (read (x.eval a)).length≤520) (hy : (read (y.eval a)).length≤520) :
    read ((output op x y).eval a) = result op (read (x.eval a)) (read (y.eval a)) := by
  cases op with
  | move => exact read_withPresence ..
  | verify => rfl
  | bytes k => exact ValueBytes.output_eq k x y a hx hy
  | logic k => rw [output,ValueALU.boolean_eq,LogicRow.test_eq k x y a hx hy,result]
  | size =>
    rw [output,ValueALU.word_eq,result,length_read]
    simp only [BVExpr.eval_extract,BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
    rw [Nat.mod_eq_of_lt (by have := ((length x).eval a).isLt;omega)]

private def total (x y : BVExpr 10) : BVExpr 64 :=
  let wide (v : BVExpr 10) : BVExpr 12 := .append (.const 0#2) v rfl
  .extract 3 64 (.bin (.bin (wide x) .add (wide y)) .add (.const 7))

private theorem total_eq (x y : BVExpr 10) (a : BVExpr.Assignment) :
    ((total x y).eval a).toNat = VM.units ((x.eval a).toNat+(y.eval a).toNat) := by
  have hx := (x.eval a).isLt
  have hy := (y.eval a).isLt
  simp only [total,BVExpr.eval_extract,BVExpr.eval_bin,BVExpr.eval_append,BVExpr.eval_const,BVBinOp.eval_add,
    BitVec.extractLsb'_toNat,BitVec.toNat_add,BitVec.toNat_append,Nat.shiftRight_eq_div_pow]
  simp only [show (0#2).toNat <<< 10=0 from rfl,Nat.zero_or]
  change (((x.eval a).toNat+(y.eval a).toNat)%4096+7)%4096/8%2^64 = ((x.eval a).toNat+(y.eval a).toNat+7)/8
  omega

def tariff (op : Op) (x y : Row) : BVExpr 64 :=
  match op with
  | .size => .const 0
  | .logic .equal => total (ValueBytes.longest x y) (.const 0)
  | _ => total (length x) (if binary op then length y else .const 0)

def cost (op : Op) (x y : Bytes) : Nat :=
  match op with
  | .size => 0
  | .logic .equal => VM.units (max x.length y.length)
  | _ => VM.units (x.length + (if binary op then y.length else 0))

theorem tariff_eq (op : Op) (x y : Row) (a : BVExpr.Assignment) :
    ((tariff op x y).eval a).toNat = cost op (read (x.eval a)) (read (y.eval a)) := by
  cases op with
  | size => rfl
  | move | verify => simp only [tariff,cost,binary,total_eq,length_read];rfl
  | bytes k =>
    simp only [tariff,cost,total_eq,length_read,binary]
    by_cases h : k.binary=true <;> simp [h]

  | logic k =>
    cases k <;> simp only [tariff,cost,binary,LogicRow.binary,total_eq,ValueBytes.longest_eq,length_read]
    all_goals first | rfl | simp

def writes : Op → Bool
  | .verify => false
  | _ => true

/-- Every result that can be published has a live row, including MOVE
from a register with arbitrary private presence metadata. -/
theorem output_present (op : Op) (x y : Row) (a : BVExpr.Assignment) (published : writes op=true) :
    ((output op x y).eval a).getLsbD 0=true := by
  have makeLive (n : BVExpr 10) (p : BVExpr 4160) :
      ((make n p).eval a).getLsbD 0=true := by
    change ((p.eval a ++ (n.eval a ++ 1#1)).getLsbD 0)=_
    simp only [BitVec.getLsbD_append,show 0<11 by decide,show 0<1 by decide,if_true];rfl
  cases op with
  | verify => contradiction
  | move => rw [output,presence_eq];simp [CompiledMerkle.flag]
  | size => exact makeLive _ _
  | bytes k =>
    rw [output,ValueBytes.output]
    split <;> exact makeLive _ _
  | logic k =>
    rw [output,ValueALU.boolean,HeaderFacts.select_eq];split <;> exact makeLive _ _

def validates : Op → Row → BVExpr 129 → BVExpr 129
  | .verify, x, paid => HeaderFacts.select (RowTruth.truth x) paid (.const 0)
  | _, _, paid => paid

def valid : Op → Bytes → Bool
  | .verify, x => ReleaseWords.truth x
  | _, _ => true

theorem validates_eq (op : Op) (x : Row) (paid : BVExpr 129) (a : BVExpr.Assignment)
    (fit : (read (x.eval a)).length≤520) :
    ExecMeter.answer ((validates op x paid).eval a)=
      if valid op (read (x.eval a)) then ExecMeter.answer (paid.eval a) else none := by
  cases op <;> try rfl
  rw [validates,HeaderFacts.select_eq,RowTruth.truth_eq x a fit,valid]
  split
  · rfl
  · simp [ExecMeter.answer]

/-- Apply the two read fees before the instruction tariff. Each update
checks the full-width sum against the remaining 32-bit meter. -/
def billed (meter : BVExpr 128) (l r fee : BVExpr 64) : BVExpr 129 :=
  let first := ArithmeticCharge.update false meter l r (.const 0)
  HeaderFacts.select (.extract 128 1 first)
    (ArithmeticCharge.update false (.extract 0 128 first) fee (.const 0) (.const 0)) (.const 0)

theorem billed_eq (meter : BVExpr 128) (l r fee : BVExpr 64) (a : BVExpr.Assignment) :
    ExecMeter.answer ((billed meter l r fee).eval a) =
      (ArithmeticCharge.expected false (ExecMeter.unpack (meter.eval a)) (l.eval a).toNat (r.eval a).toNat 0).bind
        (fun c => ArithmeticCharge.expected false c (fee.eval a).toNat 0 0) := by
  let z : BVExpr 1 := .const 0
  let first := ArithmeticCharge.update false meter l r z
  have before_ := ArithmeticCharge.update_eq false meter l r z a
  change ExecMeter.answer (first.eval a) = ArithmeticCharge.expected false (ExecMeter.unpack (meter.eval a)) (l.eval a).toNat (r.eval a).toNat 0 at before_
  rw [←before_,billed,HeaderFacts.select_eq]
  have flag : CompiledMerkle.flag a (.extract 128 1 first)=(first.eval a).getLsbD 128 := by
    simp only [CompiledMerkle.flag,BVExpr.eval_extract,BitVec.getLsbD_extractLsb'];rfl
  change ExecMeter.answer (if CompiledMerkle.flag a (.extract 128 1 first) then _ else _) = _
  rw [flag]
  cases ok : (first.eval a).getLsbD 128 with
  | false => simp only [Bool.false_eq_true,if_false,ExecMeter.answer,ok,Option.bind_none,BVExpr.eval_const];decide
  | true =>
    simp only [if_true,ExecMeter.answer,ok,Option.bind_some]
    exact ArithmeticCharge.update_eq false (.extract 0 128 first) fee (.const 0) (.const 0) a

end RegScript.NanoBase.OrdinaryRow
