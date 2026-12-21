import RegScript.CSource.Clang.Import

namespace RegScript.CSource.Clang

/-- The reflected tree must parse to the complete imported record. -/
def Imported.parsed (x : Imported) : Prop := read x.source = some x.program

open Lean Meta Elab Tactic in
/-- Supply reflexivity proofs for both premises of `recover`. Let the
kernel reduce the parser and the regenerated tree once, avoiding a
second evaluation of the same large strings during elaboration. -/
elab "check_clang_read" : tactic => liftMetaTactic fun goal => do
  for sub in ← goal.apply (mkConst ``recover) do
    let some (_,lhs,_) := (← sub.getType).eq? | throwError "expected equality"
    sub.assign (← mkEqRefl lhs)
  return []

end RegScript.CSource.Clang
