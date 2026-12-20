import RegScript.CSource.Dispatch.Lookup
import RegScript.CSource.Value.Inverse

namespace RegScript.CSource.Dispatch
open RestrictedC.Verifier Clang ValueOperand

variable {unit : List Imported} (included : unit ⊆ Release.imports)
include included

/-- A release entry is identified by its translation unit and index.
The name must agree with the one read from the actual program. -/
theorem selected (i : Fin unit.length) {name : String} (tree : Tree)
    (named : name = (unit.get i).program.name) :
    tree = (unit.get i).source ↔ Clang.read tree = lookup name := by
  rw [named]
  exact (read_lookup_iff (included (List.get_mem unit i)) tree).symm

theorem agree {α : Type} {fields : Tree → Option α} {emit : α → Program}
    {spec : α} {name : String} (i : Fin unit.length) (tree : Tree)
    (ok : decodeHandler fields emit (unit.get i).source = some spec)
    (named : name = (unit.get i).program.name) :
    decodeHandler fields emit tree = some spec ↔ Clang.read tree = lookup name :=
  (decode_unique ok).trans (selected included i tree named)

end RegScript.CSource.Dispatch
