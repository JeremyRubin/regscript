import RegScript.Nano.Symbolic.PredicateBit
import RegScript.Nano.Symbolic.Read

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage

variable {env : BVExpr.Assignment} {ctx : VM.Context}

def writeBytes (dst : Nat) (bs : Bytes) : Handler :=
  lastStep (write dst (bs.map literal))

theorem writeBytes_eq (dst : Nat) (bs : Bytes) :
    Correct env ctx (writeBytes dst bs) (ReleaseMachine.write dst bs) := by
  simpa only [writeBytes, literal_eq] using
    (writeLast_eq (env := env) (ctx := ctx) dst (bs.map literal))

def truthWord (p : Predicate) : Value :=
  List.replicate 7 (literal 0) ++ [HeaderFacts.select (predicateBit p) (literal 1) (literal 0)]

def writeTruth (dst : Nat) (p : Predicate) : Handler :=
  lastStep (write dst (truthWord p))

theorem truthWord_eq (p : Predicate) (b : Bool) (ok : p.eval env = b) :
    readValue env (truthWord p) = ReleaseWords.predicate b := by
  simp only [truthWord, readValue, List.map_append, List.map_singleton, byte,
    HeaderFacts.select_eq, predicateBit_eq, ok]
  cases b <;> rfl

theorem writeTruth_eq (dst : Nat) (p : Predicate) (b : Bool) (ok : p.eval env = b) :
    Correct env ctx (writeTruth dst p) (ReleaseMachine.write dst (ReleaseWords.predicate b)) := by
  rw [← truthWord_eq p b ok]
  exact writeLast_eq _ _

theorem truth_eq (v : Value) :
    (nonzero v).eval env = ReleaseWords.truth (readValue env v) := by
  rw [nonzero_eq, ReleaseWords.truth]
  generalize readValue env v = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.any_cons, List.all_cons, ih, Bool.not_and]; rfl

def equalOp (os : List Nat) (dst : Nat) : Handler :=
  operand os fun a => operand os fun b =>
    charge (VM.units (max a.length b.length)) (writeTruth dst (equal a b))

theorem equalOp_eq (os : List Nat) (dst : Nat) :
    Correct env ctx (equalOp os dst) (do
      let a ← ReleaseWords.operand (ReleaseMachine.effects os.head?)
      let b ← ReleaseWords.operand (ReleaseMachine.effects os.head?)
      ReleaseMachine.debit (VM.units (max a.length b.length))
      ReleaseMachine.write dst (ReleaseWords.predicate (a == b))) := by
  unfold equalOp
  refine operand_eq os fun a => operand_eq os fun b => ?_
  simp only [readValue, List.length_map]
  refine charge_eq _ (writeTruth_eq _ _ _ ?_)
  rw [Bool.eq_iff_iff, equal_eq, beq_iff_eq]

def binaryTruth (os : List Nat) (op : UInt8) (dst : Nat) : Handler :=
  operand os fun a => operand os fun b =>
    charge (VM.units (a.length+b.length)) <|
    writeTruth dst (.gate (if op == 8 then .and else .or) (nonzero a) (nonzero b))

theorem binaryTruth_eq (os : List Nat) (op : UInt8) (dst : Nat) :
    Correct env ctx (binaryTruth os op dst) (do
      let a ← ReleaseWords.operand (ReleaseMachine.effects os.head?)
      let b ← ReleaseWords.operand (ReleaseMachine.effects os.head?)
      ReleaseMachine.debit (VM.units (a.length+b.length))
      ReleaseMachine.write dst (ReleaseWords.predicate (if op == 8 then
        ReleaseWords.truth a && ReleaseWords.truth b else
        ReleaseWords.truth a || ReleaseWords.truth b))) := by
  unfold binaryTruth
  refine operand_eq os fun a => operand_eq os fun b => ?_
  simp only [show ∀ v, (readValue env v).length = v.length from fun v => List.length_map _]
  refine charge_eq _ (writeTruth_eq _ _ _ ?_)
  rw [← truth_eq, ← truth_eq]
  split <;> rfl

def unaryTruth (os : List Nat) (op : UInt8) (dst : Nat) : Handler :=
  operand os fun a => charge (VM.units a.length) <|
    if op == 0x13 then require (nonzero a) else writeTruth dst (.not (nonzero a))

theorem unaryTruth_eq (os : List Nat) (op : UInt8) (dst : Nat) :
    Correct env ctx (unaryTruth os op dst) (do
      let a ← ReleaseWords.operand (ReleaseMachine.effects os.head?)
      ReleaseMachine.debit (VM.units a.length)
      if op == 0x13 then guard (ReleaseWords.truth a)
      else ReleaseMachine.write dst (ReleaseWords.predicate (!ReleaseWords.truth a))) := by
  unfold unaryTruth
  refine operand_eq os fun a => ?_
  rw [show (readValue env a).length = a.length from List.length_map _]
  apply charge_eq
  split
  · apply require_eq
    rw [truth_eq]
  · apply writeTruth_eq
    rw [← truth_eq]
    rfl

end RegScript.NanoBase.Symbolic.Frame
