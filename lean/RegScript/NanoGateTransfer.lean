import RegScript.NanoGateBranch
import RegScript.NanoControlBranch
import RegScript.NanoPortProgram

namespace RegScript.NanoBase.GateTransfer
open Std.Tactic.BVDecide

private def bit (e : BVExpr w) (i : Fin w) : BVLogicalExpr :=
  .literal (.bin (.extract i.val 1 e) .eq (.const 1))

private theorem bit_eq (e : BVExpr w) (i : Fin w) (a : BVExpr.Assignment) :
    (bit e i).eval a=(e.eval a).getLsbD i.val := by
  change (((e.eval a).extractLsb' i.val 1)==1#1) = _
  have single (x : BitVec 1) : (x==1#1)=x.getLsbD 0 := by bv_decide
  rw [single,BitVec.getLsbD_extractLsb'];simp

private def wire (src : Layout n m) (ps : Lean.RArray (PortProgram.Port n)) (b : BVBit) : Source m :=
  match PortProgram.wire ps b with
  | .literal v => .literal v
  | .pin j => .pin (src.pin j)

private theorem wire_eq (src : Layout n m) (ps : Lean.RArray (PortProgram.Port n)) (f : Frame m) (b : BVBit) :
    (wire src ps b).read f=(PortProgram.assign (src.get f) ps).toAIGAssignment b := by
  rw [←PortProgram.wire_eq]
  cases h : PortProgram.wire ps b <;> simp [wire,h,Source.read,Layout.get]

private def lanes (src : Layout n m) (dst : Layout w m) (ps : Lean.RArray (PortProgram.Port n)) (e : BVExpr w) :
    List (Fin w) → Body m
  | [] => .skip
  | i::is => (GateBranch.body (bit e i) (wire src ps) (.literal (dst.pin i) true) (.literal (dst.pin i) false)).seq
      (lanes src dst ps e is)

private theorem lanes_eq (src : Layout n m) (dst : Layout w m) (ps : Lean.RArray (PortProgram.Port n))
    (e : BVExpr w) (apart : ∀ j, dst.localPin (src.pin j)=none) (is : List (Fin w)) (f : Frame m) (s : Frame w) :
    run (lanes src dst ps e is) (dst.put f s) = some (dst.put f fun i =>
        if i∈is then (e.eval (PortProgram.assign (src.get f) ps)).getLsbD i.val else s i) := by
  have stable (t : Frame w) : src.get (dst.put f t)=src.get f := by funext j;simp [Layout.get,Layout.put,apart j]
  induction is generalizing s with
  | nil => simp [lanes,run]
  | cons i is ih =>
    rw [lanes,run,GateBranch.body_eq _ _ _ _ _ _ (wire_eq src ps _),bit_eq,stable]
    cases h : (e.eval (PortProgram.assign (src.get f) ps)).getLsbD i.val <;>
      simp only [Bool.false_eq_true,if_false,if_true,run,dst.write,Option.bind_some,ih,Option.some.injEq] <;>
      congr 1 <;> funext j <;>
      by_cases same : j=i <;> by_cases seen : j∈is <;> simp_all

/-- Materialize a bounded word without reserving workspace for its gates.
Each scalar output tests caller pins alone, with disjoint source and
destination layouts. The evaluator replaces exactly the same lanes. -/
def checked (src : Layout n m) (dst : Layout w m) (ps : Lean.RArray (PortProgram.Port n))
    (e : BVExpr w) (apart : ∀ j, dst.localPin (src.pin j)=none)
    (value : Frame n → BitVec w)
    (correct : ∀ f, e.eval (PortProgram.assign f ps)=value f) : ControlBranch.Checked m where
  body _ := lanes src dst ps e (List.finRange w)
  evaluate f := let x := value (src.get f); some (dst.put f fun i => x.getLsbD i.val)
  correct f := by
    simpa only [Layout.put_get,List.mem_finRange,if_true,correct] using
      lanes_eq src dst ps e apart (List.finRange w) f (dst.get f)

end RegScript.NanoBase.GateTransfer
