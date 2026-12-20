import RegScript.CSource.Clang.Equality
import RegScript.OperandTrees

namespace RegScript.CSource.OperandRead
open RestrictedC (OperandStep)

/-- The result type requires one selector read and one resolution.
The imported syntax must include the intervening short circuit and
pass the same selector local to both calls. -/
def read (t : Tree) : Option (OperandStep (List UInt8)) :=
  let op := OperandStep.resolve .read
  if t.same op.tree then some op else none

theorem read_iff (t : Tree) (op : OperandStep (List UInt8)) :
    read t = some op ↔ t = RestrictedC.operandProgram.tree ∧ op = RestrictedC.operandProgram := by
  dsimp only [read,RestrictedC.operandProgram]
  split
  · rename_i h
    rw [Tree.same_iff] at h
    rw [h]
    simp [eq_comm]
  · rename_i h
    rw [Tree.same_iff] at h
    simp [h]

end RegScript.CSource.OperandRead
