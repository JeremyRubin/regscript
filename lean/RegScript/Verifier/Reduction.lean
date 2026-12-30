import RegScript.CSource.Clang.Canonical
import RegScript.CSource.Clang.Table
import RegScript.Verifier.Programs.Reduction

namespace RegScript.CSource.Clang.Reduction
open RestrictedC.Verifier.Reduction

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Clang's NEON and SSE2 intrinsics expand to vector-specific builtins outside
the scalar IR. Import the portable switch on every host. -/
def imports := cPrograms! "values.c" "-U__ARM_NEON" "-U__SSE2__"
  ["byte_distance", "byte_popcount", "rs_reduce"]

theorem recovered (abi : RestrictedC.Verifier.WordABI) :
    imports.map Imported.program = programs.map (Canonical.program abi) ∧
    imports.map Imported.source = programs.map (fun p => p.tree false abi) := by
  cases abi <;> exact ⟨rfl,rfl⟩

check_clang_table imports 3 as imports_read

open Lean in
private def nativeBodies : List String := by
  run_tac do
    let file ← translationUnit (← getFileName) "packed.h"
    let source ← IO.FS.readFile file
    let bodies ← regions.mapM fun (name,_) => do
      let [_,tail] := source.splitOn s!"/* BEGIN Lean: {name} */\n"
        | throwError "missing or duplicate {name} marker"
      let [body,_] := tail.splitOn s!"\n/* END Lean: {name} */"
        | throwError "missing or duplicate {name} end marker"
      pure body
    (← Elab.Tactic.getMainGoal).assign (toExpr bodies)

open Lean in
private def generatedBodies : List String := by
  run_tac (← Elab.Tactic.getMainGoal).assign (toExpr (regions.map Prod.snd))

/-- Check the complete generated implementation, including the optional
vector loops, even when the host preprocessor excludes one or both. -/
theorem generated_source : nativeBodies = generatedBodies := by rfl

end RegScript.CSource.Clang.Reduction
