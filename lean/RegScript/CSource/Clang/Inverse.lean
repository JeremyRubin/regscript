import RegScript.CSource.Clang.Equality
import RegScript.Verifier.Trees

namespace RegScript.CSource
open RestrictedC.Verifier

variable {α : Type} {fields : Tree → Option α} {emit : α → Program} {spec : α}

/-- The independent reader checks the statement shapes. Rendering
its result must also reproduce every cast, type and operand. -/
def decodeHandler (fields : Tree → Option α) (emit : α → Program) (tree : Tree) :=
  (fields tree).filter fun p => tree.same ((emit p).tree false)

theorem decodeHandler.rebuild {tree : Tree} (ok : decodeHandler fields emit tree = some spec) :
    tree = (emit spec).tree false :=
  (Tree.same_iff _ _).mp (Option.filter_eq_some_iff.mp ok).2

theorem decodeHandler.unique {t u : Tree} (ok : decodeHandler fields emit t = some spec) :
    decodeHandler fields emit u = some spec ↔ u = t :=
  ⟨fun other => (decodeHandler.rebuild other).trans (decodeHandler.rebuild ok).symm, fun eq => eq.symm ▸ ok⟩

theorem decodeHandler.exact_iff (tree : Tree) (accepted : fields ((emit spec).tree false) = some spec) :
    decodeHandler fields emit tree = some spec ↔ tree = (emit spec).tree false := by
  apply decodeHandler.unique
  exact Option.filter_eq_some_iff.mpr ⟨accepted,(Tree.same_iff _ _).mpr rfl⟩

end RegScript.CSource
