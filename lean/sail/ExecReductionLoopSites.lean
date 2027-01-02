import Execution.Audit
import RegScript.ReleaseReduction

/-! L1 has a grouped loop and a short tail. The other five modes
    each have a scalar loop and a two-pointer loop. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

open ReleaseReduction

def entry : Mode → Nat
  | .l1 => 421
  | .l0 => 594
  | .l2sq => 559
  | .linf => 575
  | .dot => 547
  | .hamming => 607

inductive Kind where
  | dot | l2sq | linf | l0 | hamming
  deriving DecidableEq

def Kind.mode : Kind → Mode
  | .dot => .dot
  | .l2sq => .l2sq
  | .linf => .linf
  | .l0 => .l0
  | .hamming => .hamming

def wide (k : Kind) := k = .dot ∨ k = .l2sq
instance (k : Kind) : Decidable (wide k) := by unfold wide; infer_instance

def scalar : Kind → Nat
  | .dot => 651
  | .l2sq => 659
  | .linf => 671
  | .l0 => 687
  | .hamming => 697

def head (k : Kind) (vector : Bool) : Nat :=
  match k with
  | .dot => if vector then 551 else 653
  | .l2sq => if vector then 563 else 661
  | .linf => if vector then 583 else 677
  | .l0 => if vector then 598 else 690
  | .hamming => if vector then 611 else 700

def branch (k : Kind) (vector : Bool) : Nat :=
  match k with
  | .dot => if vector then 557 else 657
  | .l2sq => if vector then 573 else 669
  | .linf => if vector then 582 else 676
  | .l0 => if vector then 605 else 695
  | .hamming => if vector then 627 else 714

def exitSite (k : Kind) (vector : Bool) :=
  if k = .linf then (if vector then 649 else 718) else branch k vector + 1

def cursor (vector : Bool) := if vector then 13 else 18
def accReg (k : Kind) (vector : Bool) := if vector ∧ ¬ wide k then 11 else 12

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
