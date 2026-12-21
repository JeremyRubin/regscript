import RegScript.Verifier.Programs.Walk

namespace RegScript.CSource.Step.Code
open RestrictedC.Verifier.Walk (lowerStep)

def prepend (x : Code) : Option Code → Code
  | none => x
  | some y => .seq x y

/-- A C compound statement forgets the grouping of adjacent sequences.
The reader folds right within each block, keeping each arm separate. -/
def flatten : Code → Option Code → Code
  | .seq x y, rest => flatten x (some (flatten y rest))
  | .act a, rest => prepend (.act a) rest
  | .single t a, rest => prepend (.single t a) rest
  | .branch t x, rest => prepend (.branch t (flatten x none)) rest
  | .elseIf t x u y, rest =>
    prepend (.elseIf t (flatten x none) u (flatten y none)) rest

theorem lower_flatten (x : Code) (rest : Option Code) :
    lowerStep (flatten x rest) = lowerStep x ++ rest.toList.flatMap lowerStep := by
  induction x generalizing rest with
  | seq x y ihx ihy =>
    simp only [flatten, ihx, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ihy, lowerStep, List.append_assoc]
  | act | single => cases rest <;> simp [flatten, prepend, lowerStep]
  | branch t x ih => cases rest <;> simp [flatten, prepend, lowerStep, ih]
  | elseIf t x u y ihx ihy => cases rest <;> simp [flatten, prepend, lowerStep, ihx, ihy]

end RegScript.CSource.Step.Code
