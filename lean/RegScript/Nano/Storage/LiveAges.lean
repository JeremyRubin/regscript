import Init.Data.List.FinRange
import Lean.Compiler.CSimpAttr

namespace RegScript.NanoBase

/-- Ages in the live prefix of a bounded physical bank. The executable
enumerator constructs one index per requested row. -/
def liveAges (capacity used : Nat) := (List.finRange capacity).take used

private def enumerateAges (capacity used : Nat) : List (Fin capacity) :=
  (List.finRange (min used capacity)).map (fun i => i.castLE (Nat.min_le_right ..))

@[simp] theorem liveAges_eq (capacity used : Nat) : liveAges capacity used=(List.finRange capacity).take used := rfl

@[csimp] theorem compile_liveAges : liveAges=enumerateAges := by
  funext capacity used
  apply List.ext_getElem
  · simp [liveAges,enumerateAges]
  · intro i _ _
    apply Fin.ext
    simp [liveAges,enumerateAges]

end RegScript.NanoBase
