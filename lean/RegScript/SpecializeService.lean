import Lean

open Lean Elab Command

/-- Specialize a release function at proved replacement services. The
subtype ensures the generated executable and its proof name the same
term. The replacement equalities must relate whole functions. -/
elab "specialize_service " dst:ident " from " src:ident " using " eqs:ident,+ : command => do
  let pair := mkIdent (dst.getId.appendAfter "Certified")
  let proof := mkIdent (dst.getId.appendAfter "_eq")
  let rules ← eqs.getElems.mapM fun e => `(Parser.Tactic.simpLemma| ← $e:term)
  elabCommand (← `(private def $pair : { f // f = $src } := by
    unfold $src
    simp only [$rules,*]
    exact ⟨_, rfl⟩))
  elabCommand (← `(def $dst := ($pair).val))
  elabCommand (← `(theorem $proof : $dst = $src := ($pair).property))

