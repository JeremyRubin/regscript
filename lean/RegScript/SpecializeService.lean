import Lean

open Lean Meta Elab Command

/-- Substitute proved services in the defining expression. Emitting the
simplified expression directly keeps equality transports out of executable
code. The kernel checks the generated function equality separately. -/
elab "specialize_service " dst:ident " from " src:ident " using " eqs:ident,+ : command => do
  let name := (← getCurrNamespace) ++ dst.getId
  liftTermElabM do
    let source ← realizeGlobalConstNoOverloadWithInfo src
    let .defnInfo info ← getConstInfo source | throwError "expected a definition"
    let mut rules : SimpTheorems := {}
    for eq in eqs.getElems do
      rules ← rules.addConst (← realizeGlobalConstNoOverloadWithInfo eq) (inv := true)
    let ctx ← Simp.mkContext { zeta := false, iota := false, beta := false, proj := false }
      (simpTheorems := #[rules]) (congrTheorems := ← getSimpCongrTheorems)
    let (result, _) ← simp info.value ctx
    let some h := result.proof? | throwError "no service substitutions in {source}"
    addAndCompile <| .defnDecl {info with name, value := result.expr}
    let levels := info.levelParams.map Level.param
    addDecl <| .thmDecl {
      name := name.appendAfter "_eq"
      levelParams := info.levelParams
      type := ← mkEq (mkConst name levels) (mkConst source levels)
      value := ← mkEqSymm h }
