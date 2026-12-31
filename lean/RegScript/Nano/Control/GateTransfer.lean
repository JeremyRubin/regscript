import RegScript.Nano.Control.GateBranch
import RegScript.Nano.Control.ControlBranch
import RegScript.Nano.Program.PortProgram

namespace RegScript.NanoBase.GateTransfer
open Std.Tactic.BVDecide

def bit (e : BVExpr w) (i : Fin w) : BVLogicalExpr :=
  .literal (.bin (.extract i.val 1 e) .eq (.const 1))

theorem bit_eq (e : BVExpr w) (i : Fin w) (a : BVExpr.Assignment) :
    (bit e i).eval a=(e.eval a).getLsbD i.val := by
  change (((e.eval a).extractLsb' i.val 1)==1#1) = _
  have single (x : BitVec 1) : (x==1#1)=x.getLsbD 0 := by bv_normalize
  rw [single,BitVec.getLsbD_extractLsb'];simp

private def wire (src : Layout n m) (ps : Lean.RArray (PortProgram.Port n)) (b : BVBit) : Source m :=
  match PortProgram.wire ps b with
  | .literal v => .literal v
  | .pin j => .pin (src.pin j)

private theorem wire_eq (src : Layout n m) (ps : Lean.RArray (PortProgram.Port n)) (f : Frame m) (b : BVBit) :
    (wire src ps b).read f=(PortProgram.assign (src.get f) ps).toAIGAssignment b := by
  rw [←PortProgram.wire_eq]
  cases h : PortProgram.wire ps b <;> simp [wire,h,Source.read,Layout.get]

private def lanes (src : Layout n m) (dst : Layout w m) (ps : Lean.RArray (PortProgram.Port n)) (e : Fin w → BVLogicalExpr) :
    List (Fin w) → Body m
  | [] => .skip
  | i::is => (GateBranch.body (e i) (wire src ps) (.literal (dst.pin i) true) (.literal (dst.pin i) false)).seq
      (lanes src dst ps e is)

private theorem lanes_eq (src : Layout n m) (dst : Layout w m) (ps : Lean.RArray (PortProgram.Port n))
    (e : Fin w → BVLogicalExpr) (apart : ∀ j, dst.localPin (src.pin j)=none) (is : List (Fin w)) (f : Frame m) (s : Frame w) :
    run (lanes src dst ps e is) (dst.put f s) = some (dst.put f fun i =>
        if i∈is then (e i).eval (PortProgram.assign (src.get f) ps) else s i) := by
  have stable (t : Frame w) : src.get (dst.put f t)=src.get f := by funext j;simp [Layout.get,Layout.put,apart j]
  induction is generalizing s with
  | nil => simp [lanes,run]
  | cons i is ih =>
    rw [lanes,run,GateBranch.body_eq _ _ _ _ _ _ (wire_eq src ps _),stable]
    cases h : (e i).eval (PortProgram.assign (src.get f) ps) <;>
      simp only [Bool.false_eq_true,if_false,if_true,run,dst.write,Option.bind_some,ih,Option.some.injEq] <;>
      congr 1 <;> funext j <;>
      by_cases same : j=i <;> by_cases seen : j∈is <;> simp_all

/-- Each lane may read a different predicate on the same input ports.
The replacement preserves every caller pin outside the destination. -/
def projected (src : Layout n m) (dst : Layout w m) (ps : Lean.RArray (PortProgram.Port n))
    (e : Fin w → BVLogicalExpr) (apart : ∀ j, dst.localPin (src.pin j)=none)
    (value : Frame n → Frame w)
    (correct : ∀ f i, (e i).eval (PortProgram.assign f ps)=value f i) : ControlBranch.Checked m where
  body _ := lanes src dst ps e (List.finRange w)
  evaluate f := let x := value (src.get f); some (dst.put f x)
  correct f := by
    simpa only [Layout.put_get,List.mem_finRange,if_true,correct] using
      lanes_eq src dst ps e apart (List.finRange w) f (dst.get f)

end RegScript.NanoBase.GateTransfer
