import RegScript.CSource.Clang.Equality
import RegScript.CursorTrees

namespace RegScript.CSource.Cursor
open RestrictedC (CursorKind CursorOp cursorTree)

/-- The function kind determines which cursor fields a statement may
touch. The final comparison also checks the operands and early exits. -/
private def statement : (k : CursorKind) → Tree → Option (CursorOp k)
  | .span, .node "IfStmt" [.node "BinaryOperator >:int" _,_] => some .checkSpan
  | .span, .node "IfStmt" [_,.node "BinaryOperator =:RsSpan" _] => some .borrow
  | .span, .node "CompoundAssignOperator +=:size_t" _ => some .skip
  | .byte, .node "IfStmt" _ => some .checkByte
  | .byte, .node "BinaryOperator =:uint8_t" _ => some .loadAndIncrement
  | .input, .node "IfStmt" _ => some .checkCount
  | .input, .node "DeclStmt" _ => some .save
  | .input, .node "CompoundAssignOperator +=:const uint8_t *" _ => some .advance
  | .input, .node "CompoundAssignOperator -=:size_t" _ => some .consume
  | _, _ => none

private def body : Tree → Option (List Tree)
  | .node _ [_,_,.node "CompoundStmt" stmts]
  | .node _ [_,_,_,.node "CompoundStmt" stmts] => some stmts.dropLast
  | _ => none

def read (k : CursorKind) (t : Tree) : Option (List (CursorOp k)) :=
  ((body t).bind (List.mapM (statement k))).filter fun ops => t.same (cursorTree ops)

private theorem statements (ops : List (CursorOp k)) :
    body (cursorTree ops) = some (ops.map CursorOp.tree) := by
  cases k <;> simp [cursorTree,body]

private theorem inverse (op : CursorOp k) : statement k op.tree = some op := by
  cases op <;> rfl

/-- Recover the exact statement order for all three cursor programs.
The final return is fixed by the kind and checked even for an empty body. -/
theorem read_iff (t : Tree) (ops : List (CursorOp k)) :
    read k t = some ops ↔ t = cursorTree ops := by
  simp only [read,Option.filter_eq_some_iff,Tree.same_iff]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  subst t
  rw [statements,Option.bind_some]
  induction ops with
  | nil => rfl
  | cons op tail ih => rw [List.map_cons,List.mapM_cons,inverse,ih]; rfl

theorem injective (xs ys : List (CursorOp k)) (eq : cursorTree xs = cursorTree ys) : xs = ys := by
  exact Option.some.inj (((read_iff _ xs).mpr rfl).symm.trans ((read_iff _ ys).mpr eq))

end RegScript.CSource.Cursor
