import RegScript.CSourceTree

namespace RegScript.CSource.Tree

/- Compare every typed node, including the order and arity of its children. -/
mutual
  def same : Tree → Tree → Bool
    | .node a xs, .node b ys => a == b && sameList xs ys
  def sameList : List Tree → List Tree → Bool
    | [], [] => true
    | x::xs, y::ys => same x y && sameList xs ys
    | _, _ => false
end

@[simp] theorem same_iff (x y : Tree) : same x y = true ↔ x = y := by
  induction x using Tree.rec (motive_2 := fun xs =>
      ∀ ys, sameList xs ys = true ↔ xs = ys) generalizing y with
  | node a xs ih => cases y; simp [same, ih]
  | nil => rename_i ys; cases ys <;> simp [sameList]
  | cons x xs ih rest => rename_i ys; cases ys <;> simp [sameList, ih, rest]

end RegScript.CSource.Tree
