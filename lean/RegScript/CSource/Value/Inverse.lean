import RegScript.CSource.Clang.Equality
import RegScript.CSource.Value.Operands
import RegScript.Verifier.Trees

namespace RegScript.CSource.ValueOperand
open RestrictedC.Verifier

def readLiteral (n : Nat) := number ((Expr.num n i).tree .ullong)

def readShift (tree : Tree) : Option (Fin 64) := do
  let shift ← number tree
  if h : shift < 64 then some ⟨shift,h⟩ else none

theorem readShift_tree (s : Fin 64) (ok : readLiteral s.val = some s.val) :
    readShift ((Expr.num s.val i).tree .ullong) = some s := by
  unfold readLiteral at ok
  simp only [readShift,ok,bind,Option.bind_some,s.isLt,↓reduceDIte]

variable {α : Type} {fields : Tree → Option α} {emit : α → Program} {spec : α}

/-- The independent reader checks the statement shapes. Rendering
its result must also reproduce every cast, type and operand. -/
def decodeHandler (fields : Tree → Option α) (emit : α → Program) (tree : Tree) :=
  (fields tree).filter fun p => tree.same ((emit p).tree false)

theorem rebuild {tree : Tree} (ok : decodeHandler fields emit tree = some spec) :
    tree = (emit spec).tree false :=
  (Tree.same_iff _ _).mp (Option.filter_eq_some_iff.mp ok).2

theorem decode_unique {t u : Tree} (ok : decodeHandler fields emit t = some spec) :
    decodeHandler fields emit u = some spec ↔ u = t :=
  ⟨fun other => (rebuild other).trans (rebuild ok).symm, fun eq => eq.symm ▸ ok⟩

theorem decode_iff (tree : Tree) (accepted : fields ((emit spec).tree false) = some spec) :
    decodeHandler fields emit tree = some spec ↔ tree = (emit spec).tree false := by
  apply decode_unique
  exact Option.filter_eq_some_iff.mpr ⟨accepted,(Tree.same_iff _ _).mpr rfl⟩

end RegScript.CSource.ValueOperand
