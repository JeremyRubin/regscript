import RegScript.Nano.Hashing.ShaMessage
import RegScript.Nano.Symbolic.WordSchedule
import RegScript.ReleaseControl

namespace RegScript.NanoBase.Symbolic
open Std.Tactic.BVDecide ShaMessage

abbrev Value := List ByteExpr
abbrev Predicate := BVLogicalExpr

def nonzero : Value → Predicate
  | [] => .const false
  | x::xs => .gate .or (.not (.literal (.bin x .eq (.const 0)))) (nonzero xs)

def readValue (env : BVExpr.Assignment) (v : Value) : List UInt8 :=
  v.map (byte env)

theorem nonzero_eq (v : Value) (env : BVExpr.Assignment) :
    (nonzero v).eval env = (readValue env v).any (· != 0) := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    change (!(x.eval env == 0#8) || (nonzero xs).eval env) =
      ((UInt8.ofBitVec (x.eval env) != 0) || (readValue env xs).any (· != 0))
    rw [ih]
    have eq : (x.eval env == 0#8) = (UInt8.ofBitVec (x.eval env) == 0) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq,beq_iff_eq,← UInt8.toBitVec_inj]
      rfl
    rw [eq]
    rfl

/-- The selector and byte count are public. A missing predicate means
the width check failed before either arm can execute. -/
def condition (sel : UInt8) (v : Value) : Option Predicate :=
  if (decide (sel.toNat < 15) || decide (sel.toNat ≥ 64)) && v.length != 8 then none
  else if decide (sel.toNat < 32) || decide (sel.toNat ≥ 48) then some (nonzero v)
  else some (.const false)

theorem condition_eq (sel : UInt8) (v : Value) (env : BVExpr.Assignment) :
    (condition sel v).map (BVLogicalExpr.eval env) =
      ReleaseControl.branchTruth sel (readValue env v) := by
  have size : (readValue env v).length = v.length := List.length_map _
  simp only [condition,ReleaseControl.branchTruth,size]
  split
  · rfl
  · split
    · exact congrArg some (nonzero_eq v env)
    · rfl

/-- Both continuations are wired before the witness is assigned. -/
def branch (sel : UInt8) (v : Value) (yes no : Predicate) : Predicate :=
  match condition sel v with
  | none => .const false
  | some p => .ite p yes no

theorem branch_eq (sel : UInt8) (v : Value) (yes no : Predicate) (env : BVExpr.Assignment) :
    (branch sel v yes no).eval env =
      ((ReleaseControl.branchTruth sel (readValue env v)).map fun b =>
        (if b then yes else no).eval env).getD false := by
  rw [← condition_eq]
  unfold branch
  cases condition sel v with
  | none => rfl
  | some p =>
    simp only [BVLogicalExpr.eval_ite,Option.map_some,Option.getD_some]
    cases p.eval env <;> rfl

end RegScript.NanoBase.Symbolic
