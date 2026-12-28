import RegScript.Nano.Symbolic.Branch

namespace RegScript.NanoBase.Symbolic
open Std.Tactic.BVDecide ShaMessage

def both (x y : Predicate) : Predicate := .gate .and x y

private def allEqual : Value → Value → Predicate → Predicate
  | [], [], p => p
  | x::xs, y::ys, p => allEqual xs ys (both p (.literal (.bin x .eq y)))
  | _, _, _ => .const false

def equal (a b : Value) : Predicate := allEqual a b (.const true)

private theorem allEqual_eq (a b : Value) (p : Predicate) (env : BVExpr.Assignment) :
    (allEqual a b p).eval env = true ↔
    p.eval env = true ∧ a.map (byte env) = b.map (byte env) := by
  induction a generalizing b p with
  | nil => cases b <;> simp [allEqual, BVLogicalExpr.eval]
  | cons x xs ih =>
    cases b with
    | nil => simp [allEqual, BVLogicalExpr.eval]
    | cons y ys =>
      rw [allEqual, ih]
      have eq : (both p (.literal (.bin x .eq y))).eval env =
          (p.eval env && (x.eval env == y.eval env)) := rfl
      simp [eq, byte, ← UInt8.toBitVec_inj, and_assoc]

theorem equal_eq (a b : Value) (env : BVExpr.Assignment) :
    (equal a b).eval env = true ↔ a.map (byte env) = b.map (byte env) := by
  rw [equal, allEqual_eq]
  exact ⟨And.right, fun h => ⟨rfl,h⟩⟩

def encode (n : Nat) (x : BVExpr w) : Value :=
  ((List.range n).map fun i => BVExpr.extract (8*i) 8 x).reverse

theorem encode_eq (n : Nat) (x : BVExpr w) (a : BVExpr.Assignment) :
    (encode n x).map (byte a) = VM.bigEndian (x.eval a).toNat n := by
  simp only [encode, VM.bigEndian, List.map_reverse, List.map_map]
  rfl

/-- Shape errors are known during compilation. A value-dependent failure
remains a predicate on the input wires. -/
structure Checked where
  valid : BVLogicalExpr
  data : Value

def Checked.eval (env : BVExpr.Assignment) (v : Checked) : Option Bytes :=
  if v.valid.eval env then some (v.data.map (byte env)) else none

def verify (result : Option Checked) (expected : Value) : Predicate :=
  match result with
  | none => .const false
  | some out => both out.valid (equal out.data expected)

theorem verify_eq (result : Option Checked) (expected : Value) (env : BVExpr.Assignment) :
    (verify result expected).eval env = true ↔
      result.bind (Checked.eval env) = some (readValue env expected) := by
  cases result with
  | none => simp [verify,BVLogicalExpr.eval]
  | some out =>
    change (out.valid.eval env && (equal out.data expected).eval env) = true ↔ _
    rw [Bool.and_eq_true,equal_eq]
    simp only [Option.bind_some,Checked.eval,readValue]
    split <;> simp_all

theorem verify_rows (result : Option Checked) (expected : Value)
    (i : Nat) (rows : Array WordSchedule.Row)
    (compiled : WordSchedule.compile (verify result expected) = .ok (i,rows))
    (env : BVExpr.Assignment) :
    (WordSchedule.reconstruct i rows).map (BVLogicalExpr.eval env) = some true ↔
      result.bind (Checked.eval env) = some (readValue env expected) := by
  rw [WordSchedule.compile_correct _ _ _ compiled,Option.some.injEq,verify_eq]

end RegScript.NanoBase.Symbolic
