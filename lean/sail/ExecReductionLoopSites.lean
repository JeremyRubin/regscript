import Execution.Audit
import RegScript.ReleaseReduction

/-! L1 has a grouped loop and a short tail. The other five modes
    each have a scalar loop and a two-pointer loop. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

open ReleaseReduction

def entry : Mode → Nat
  | .l1 => 70
  | .l0 => 545
  | .l2sq => 510
  | .linf => 526
  | .dot => 498
  | .hamming => 558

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
  | .dot => 602
  | .l2sq => 610
  | .linf => 622
  | .l0 => 638
  | .hamming => 648

def head (k : Kind) (vector : Bool) : Nat :=
  match k with
  | .dot => if vector then 502 else 604
  | .l2sq => if vector then 514 else 612
  | .linf => if vector then 534 else 628
  | .l0 => if vector then 549 else 641
  | .hamming => if vector then 562 else 651

def branch (k : Kind) (vector : Bool) : Nat :=
  match k with
  | .dot => if vector then 508 else 608
  | .l2sq => if vector then 524 else 620
  | .linf => if vector then 533 else 627
  | .l0 => if vector then 556 else 646
  | .hamming => if vector then 578 else 665

def exitSite (k : Kind) (vector : Bool) :=
  if k = .linf then (if vector then 600 else 669) else branch k vector + 1

def cursor (vector : Bool) := if vector then 19 else 18
def accReg (k : Kind) (vector : Bool) := if vector ∧ ¬ wide k then 11 else 12

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
