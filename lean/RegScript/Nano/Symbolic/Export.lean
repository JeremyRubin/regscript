import RegScript.Nano.Symbolic.TreePredicate
import RegScript.Nano.Symbolic.WordSchedule

namespace RegScript.NanoBase.WordSchedule
open Std.Tactic.BVDecide

/-- Visit at most as many tree nodes as the candidate has rows. Computing
the entire unshared size would be prohibitive for a shared hash circuit. -/
def exportRows (p : BVLogicalExpr) : Nat × Array Row :=
  match compile p with
  | .ok (i, rows) =>
    if (Tree.predicate p).remaining rows.size = 0 then (i,rows) else Tree.emit p
  | .error _ => Tree.emit p

theorem exportRows_eq (p : BVLogicalExpr) :
    let out := exportRows p
    (∀ env, (reconstruct out.1 out.2).map (BVLogicalExpr.eval env) = some (p.eval env)) ∧
      out.2.size ≤ Tree.rowBound p := by
  have fallback :
      (∀ env, (reconstruct (Tree.emit p).1 (Tree.emit p).2).map (BVLogicalExpr.eval env) =
        some (p.eval env)) ∧ (Tree.emit p).2.size ≤ Tree.rowBound p := by
    refine ⟨fun env => ?_, Nat.le_of_eq (Tree.emit_eq p).2⟩
    rw [(Tree.emit_eq p).1, Option.map_some, expand_eq]
  unfold exportRows
  split
  · rename_i i rows h
    split
    · rename_i small
      rw [(Tree.predicate p).subtract] at small
      exact ⟨compile_correct p i rows h, Nat.sub_eq_zero_iff_le.mp small⟩
    · exact fallback
  · exact fallback

end RegScript.NanoBase.WordSchedule
