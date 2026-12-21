import RegScript.CSource.Clang.Inverse
import RegScript.CSource.Value.Operands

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

end RegScript.CSource.ValueOperand
