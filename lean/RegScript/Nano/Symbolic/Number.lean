import RegScript.Nano.Symbolic.Fields
import RegScript.Nano.Symbolic.Truth

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage

def number (v : Value) : BVExpr 64 :=
  .extract 0 64 (ByteOutput.pack v.reverse)

def value64 (env : BVExpr.Assignment) (x : BVExpr 64) := UInt64.ofBitVec (x.eval env)

theorem number_eq (v : Value) (env : BVExpr.Assignment) :
    value64 env (number v) = (VM.unsigned (readValue env v)).toUInt64 := by
  simp only [value64, number, BVExpr.eval_extract, BitVec.extractLsb', pack_eq,
    List.map_reverse, List.reverse_reverse, Nat.shiftRight_zero]
  rfl

def wordNumber (v : Value) : BVExpr 64 := number v.reverse

theorem wordNumber_eq (v : Value) (env : BVExpr.Assignment) :
    value64 env (wordNumber v) = (VM.unsigned (readValue env v).reverse).toUInt64 := by
  rw [wordNumber,number_eq,readValue,List.map_reverse]
  rfl

def numeric (sel : UInt8) (v : Value) : Option (BVExpr 64) := do
  let i := sel.toNat
  if i < 15 ∨ (64 ≤ i ∧ i < 128) then guard (v.length = 8)
  else if 32 ≤ i ∧ i < 48 then return .const 0
  else guard (v.length = 1)
  return wordNumber v

theorem numeric_eq (sel : UInt8) (v : Value) (env : BVExpr.Assignment) :
    (numeric sel v).map (value64 env) = ReleaseWords.numeric sel (readValue env v) := by
  simp only [numeric, ReleaseWords.numeric, show (readValue env v).length = v.length from
    List.length_map _, guard]
  repeat' split
  all_goals first | rfl | exact congrArg some (wordNumber_eq v env)

def readNumber (os : List Nat) (k : BVExpr 64 → Handler) : Handler :=
  nextByte fun sel => selected os sel fun v => decoded (numeric sel v) k

theorem readNumber_eq {env : BVExpr.Assignment} {ctx : VM.Context}
    (os : List Nat) {k : BVExpr 64 → Handler} {g : UInt64 → ReleaseMachine.Op Unit}
    (step : ∀ x, Correct env ctx (k x) (g (value64 env x))) :
    Correct env ctx (readNumber os k)
      (ReleaseWords.readNumber (ReleaseMachine.effects os.head?) >>= g) := by
  simp only [readNumber, ReleaseWords.readNumber, bind_assoc, ReleaseMachine.effects]
  refine nextByte_eq fun sel => selected_eq os sel fun v => ?_
  rw [← numeric_eq]
  cases numeric sel v with
  | none => intro args s t _; exact .none
  | some x => exact step x

def writeWord (dst : Nat) (x : BVExpr 64) : Handler := lastStep (write dst (encode 8 x).reverse)

theorem writeWord_eq {env : BVExpr.Assignment} {ctx : VM.Context} (dst : Nat) (x : BVExpr 64) :
    Correct env ctx (writeWord dst x)
      (ReleaseMachine.write dst (ReleaseWords.word (value64 env x).toNat)) := by
  have result := writeLast_eq (env := env) (ctx := ctx) dst (encode 8 x).reverse
  rw [readValue, List.map_reverse, encode_eq] at result
  exact result

end RegScript.NanoBase.Symbolic.Frame
