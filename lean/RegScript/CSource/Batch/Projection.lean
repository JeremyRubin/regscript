import RegScript.CSource.Clang.Integer
import RegScript.Verifier.IR

namespace RegScript.CSource.BatchDecode

def integer (n : Nat) :=
  Tree.literal "int" (.node s!"IntegerLiteral {n}:{RestrictedC.Verifier.i}" [])

theorem integer_eq (n : Nat) : integer n = some n := Tree.literal_complete "int" n

open Lean Meta Elab Tactic in
/-- As in `check_clang_read`, supply only reflexivity. Let the kernel
check the projection without also asking the elaborator to normalize
the decimal reader on symbolic input. -/
elab "check_batch_projection" : tactic => liftMetaTactic fun goal => do
  let some (_,lhs,_) := (← goal.getType).eq? | throwError "expected equality"
  goal.assign (← mkEqRefl lhs)
  return []

end RegScript.CSource.BatchDecode
