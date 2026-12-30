import ExecReductionL1Code
import ExecReductionLoopStep

/-! Both L1 loops read a byte from each pointer, update the sum,
    and compare the advanced right pointer with its end. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseReduction

variable {domain : Nat → Prop} {s : Cpu} {w t : Registers} {m : RAM}
  {text : List Nat} {start fuel acc i : Nat} {full : Bool}
  {x y : UInt8} {xs ys : List UInt8}

def changes (full : Bool) : List Nat :=
  if full then [5,6,12,16,17] else [10,11,12,13,18]

def Kept (full : Bool) (w t : Registers) :=
  ∀ i, i ∉ changes full → t i = w i

private theorem fields (op : Alu) (w : Registers) (full : Bool) (x y : Nat) :
    let t := summed full op w x y
    let d := op.minus x y
    Kept full w t ∧ t (lhs full) = op.plus (w (lhs full)) 1 ∧
      t (rhs full) = op.plus (w (rhs full)) 1 ∧
      t 12 = (if full then op.subWord (magnitude op d) (op.subWord (sign d) (w 12))
        else op.plus (op.subWord (w 12) (sign d)) (magnitude op d)) := by
  refine ⟨?_, ?_⟩
  · intro i away
    cases full <;> simp [changes] at away <;>
      simp [summed, lhs, rhs, advance, put, away]
  cases full <;> exact ⟨rfl, rfl, rfl⟩

private theorem sumStep (code : L1Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+pairSite full) w m)
    (left : SourceOp.Borrow domain m (w (lhs full)) (x::xs))
    (right : SourceOp.Borrow domain m (w (rhs full)) (y::ys))
    (stop : w (stopReg full) = w (rhs full)+(y::ys).length)
    (total : w 12 = acc) (small : acc ≤ 520*255) :
    ∃ t, Kept full w t ∧ t (lhs full) = w (lhs full)+1 ∧ t (rhs full) = w (rhs full)+1 ∧
      t 12 = ReleaseReduction.step .l1 acc (x,y) ∧
      Link.AtPC text domain s (fuel+10)
        (start + (if ys = [] then (if full then 100 else 597) else pairSite full)) t m := by
  obtain ⟨keep, a, b, update⟩ := fields rv w full x.toNat y.toNat
  have leftRoom := left.room
  have rightRoom := right.room
  rw [List.length_cons] at leftRoom rightRoom stop
  rw [show rv.plus (w (lhs full)) 1 = w (lhs full)+1 from Nat.mod_eq_of_lt (by omega)] at a
  rw [show rv.plus (w (rhs full)) 1 = w (rhs full)+1 from Nat.mod_eq_of_lt (by omega)] at b
  rw [total] at update
  refine ⟨_, keep, a, b, update.trans ?_, hit.then_segment image (by decide) ?_⟩
  · split
    · exact (accumulate x y acc small).1
    exact (accumulate x y acc small).2
  rw [code.pair]
  obtain ⟨mx, bx⟩ := firstByte left
  obtain ⟨my, by'⟩ := firstByte right
  refine Link.Reaches.load mx bx (Link.Reaches.load my by' ?_)
  dsimp only
  rw [b]
  by_cases done : ys = []
  · rw [if_pos done, if_neg (by simp [done] at stop; omega)]
    exact .tail _ _ _ _
  have := List.length_pos_iff.mpr done
  rw [if_neg done, if_pos (by omega)]
  exact .tail _ _ _ _

theorem L1Code.bytes (code : L1Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+pairSite full) w m)
    (left : SourceOp.Borrow domain m (w (lhs full)) xs)
    (right : SourceOp.Borrow domain m (w (rhs full)) ys)
    (stop : w (stopReg full) = w (rhs full)+ys.length)
    (live : xs ≠ []) (size : ys.length = xs.length)
    (total : w 12 = acc) (bound : acc ≤ i*255) (small : i+xs.length ≤ 520) :
    ∃ t n, Kept full w t ∧ t 12 = (xs.zip ys).foldl (ReleaseReduction.step .l1) acc ∧
      Link.AtPC text domain s n (start + (if full then 100 else 597)) t m := by
  induction xs generalizing w fuel acc i ys with
  | nil => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => simp at size
    | cons y ys =>
      obtain ⟨t, kept, a, b, value, next⟩ := sumStep code image hit left right stop total (by omega)
      rw [List.zip_cons_cons, List.foldl_cons]
      simp only [List.length_cons, Nat.succ.injEq] at size
      by_cases last : ys = []
      · rw [if_pos last] at next
        subst ys
        exact ⟨_, _, kept, by simpa using value, next⟩
      rw [if_neg last] at next
      have endPtr : t (stopReg full) = t (rhs full)+ys.length := by
        rw [kept _ (by cases full <;> decide), b, stop, List.length_cons]
        omega
      have limit : ReleaseReduction.step .l1 acc (x,y) ≤ (i+1)*255 :=
        fold_bound .l1 [(x,y)] i acc bound
      have := List.length_pos_iff.mpr last
      rw [List.length_cons] at small
      obtain ⟨u, n, same, result, done⟩ := ih next (by rw [a]; exact left.tail)
        (by rw [b]; exact right.tail) endPtr (List.length_pos_iff.mp (by omega))
        size value limit (by omega)
      exact ⟨u, n, fun j h => (same j h).trans (kept j h), result, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
