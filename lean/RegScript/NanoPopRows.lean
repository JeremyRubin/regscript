import RegScript.Nano.Stack.PushGeometry

namespace RegScript.NanoBase.WalkBank
open OperandFrame

/-- The left shift used by POP touches exactly the live prefix, including
the final row whose occupancy and data are both cleared. -/
theorem popped_outside (head : Layout Width m) (tail : List (Layout Width m)) (f : Frame m)
    (j : Fin m) (off : ∀ r∈head::tail,r.localPin j=none) : popped head tail f j=f j := by
  induction tail generalizing head f with
  | nil => simp [popped,Layout.put,off head (by simp)]
  | cons next rs ih =>
    rw [popped,ih next _ (fun r h => off r (by simp [h])),Layout.put,off head (by simp)]

private theorem rows_put (rs : List (Layout Width m)) (head : Layout Width m) (f : Frame m) (v : Frame Width)
    (apart : ∀ r∈rs,before r head) : rowsAt rs (head.put f v)=rowsAt rs f := by
  apply List.map_congr_left
  intro r mem
  funext j
  simp [Layout.get,Layout.put,apart r mem j]

theorem popped_rows (head : Layout Width m) (tail : List (Layout Width m)) (f : Frame m)
    (apart : (head::tail).Pairwise before) :
    rowsAt (head::tail) (popped head tail f)=rowsAt tail f++[fun _ => false] := by
  induction tail generalizing head f with
  | nil => simp [rowsAt,popped,head.get_put]
  | cons next rs ih =>
    obtain ⟨headOff,pair⟩ := List.pairwise_cons.mp apart
    let mid := head.put f (next.get f)
    have unchanged : head.get (popped next rs mid)=head.get mid :=
      funext fun j => popped_outside next rs mid _ (fun r mem => headOff r mem j)
    have lower := ih next mid pair
    change head.get (popped next rs mid)::rowsAt (next::rs) (popped next rs mid)=next.get f::(rowsAt rs f++[fun _ => false])
    rw [unchanged,show head.get mid=next.get f from head.get_put ..,lower,rows_put rs head f (next.get f)
      (fun r hr => before_symm _ _ (headOff r (by simp [hr])))]

/-- Removing from the oldest end leaves every younger row in place. -/
theorem clearOldest_rows (rs : List (Layout Width m)) (last : Layout Width m) (f : Frame m)
    (apart : ∀ r∈rs,before r last) :
    rowsAt (rs++[last]) (last.put f (fun _ => false))=rowsAt rs f++[fun _ => false] := by
  simp only [rowsAt,List.map_append,List.map_cons,List.map_nil,last.get_put]
  exact congrArg (fun x => x++[fun _ => false]) (rows_put rs last f _ apart)

end RegScript.NanoBase.WalkBank
