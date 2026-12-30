import Execution.Audit
import RegScript.ReleaseReduction

/-! L1 has a grouped loop and a short tail. The other five modes
    each have a scalar loop and a two-pointer loop. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

open ReleaseReduction

def entry : Mode → Nat
  | .l1 => 70
  | .l0 => 544
  | .l2sq => 509
  | .linf => 525
  | .dot => 497
  | .hamming => 557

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
  | .dot => 601
  | .l2sq => 609
  | .linf => 621
  | .l0 => 637
  | .hamming => 647

def head (k : Kind) (vector : Bool) : Nat :=
  match k with
  | .dot => if vector then 501 else 603
  | .l2sq => if vector then 513 else 611
  | .linf => if vector then 533 else 627
  | .l0 => if vector then 548 else 640
  | .hamming => if vector then 561 else 650

def branch (k : Kind) (vector : Bool) : Nat :=
  match k with
  | .dot => if vector then 507 else 607
  | .l2sq => if vector then 523 else 619
  | .linf => if vector then 532 else 626
  | .l0 => if vector then 555 else 645
  | .hamming => if vector then 577 else 664

def exitSite (k : Kind) (vector : Bool) :=
  if k = .linf then (if vector then 599 else 668) else branch k vector + 1

def cursor (vector : Bool) := if vector then 19 else 18
def accReg (k : Kind) (vector : Bool) := if vector ∧ ¬ wide k then 11 else 12

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
