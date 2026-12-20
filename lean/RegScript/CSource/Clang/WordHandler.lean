import RegScript.CSource.Clang.Equality
import RegScript.Verifier.Trees

namespace RegScript.CSource
open RestrictedC.Verifier

variable {α : Type} {fields : Tree → Option (WordABI × α)} {emit : α → Program}
  {abi : WordABI} {spec : α}

/-- Retain the type of a platform-dependent constant through the
comparison. A single ABI must explain the entire function. -/
def decodeWordHandler (fields : Tree → Option (WordABI × α)) (emit : α → Program) (tree : Tree) :=
  (fields tree).filter fun (abi,p) => tree.same ((emit p).tree false abi)

theorem decodeWordHandler.rebuild {tree : Tree}
    (ok : decodeWordHandler fields emit tree = some (abi,spec)) :
    tree = (emit spec).tree false abi :=
  (Tree.same_iff _ _).mp (Option.filter_eq_some_iff.mp ok).2

theorem decodeWordHandler.unique {t u : Tree}
    (ok : decodeWordHandler fields emit t = some (abi,spec)) :
    decodeWordHandler fields emit u = some (abi,spec) ↔ u = t :=
  ⟨fun other => (decodeWordHandler.rebuild other).trans (decodeWordHandler.rebuild ok).symm,
    fun eq => eq.symm ▸ ok⟩

end RegScript.CSource
