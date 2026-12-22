import Lean.Elab.Command
import Lean.Util.CollectAxioms
import LeanRV64D.RiscvExtras

namespace RegScript.RV64.SailProof

open Lean

/-- Check every local theorem, including private intermediate results. -/
def auditExecution (allowPlatform := false) : Elab.Command.CommandElabM Unit := do
  for (name, decl) in (← getEnv).constants.map₂.toList do
    if decl.isTheorem then
      for ax in ← collectAxioms name do
        if allowPlatform && ax == ``sys_enable_experimental_extensions then continue
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "unexpected axiom {ax} in {name}"

end RegScript.RV64.SailProof
