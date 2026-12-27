import RegScript.CSource.Clang.Canonical
import RegScript.Verifier.Programs.Reader
import RegScript.Verifier.Programs.Walk
import RegScript.Verifier.Programs.Batch
import RegScript.Verifier.Programs.Stack
import RegScript.Verifier.Programs.Hash
import RegScript.Verifier.Programs.Policy
import RegScript.Verifier.Programs.Value
import RegScript.Verifier.Programs.Workspace

namespace RegScript.CSource.Clang.Release
open RestrictedC.Verifier

def generators := ProgramReader.programs ++ Walk.programs ++ Batch.programs ++ Workspace.programs ++
  Stack.programs ++ Value.programs ++ Value.headerPrograms ++
  Policy.programs ++ Policy.headerPrograms ++
  Hash.programs

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- For every shared-language generator, the independent tree projection
survives normalization on both supported LP64 targets. No C import is
needed for this comparison. -/
theorem normalize_preserves_trees (abi : WordABI) :
    (generators.map (Canonical.program abi)).map (fun p => p.tree false) =
      generators.map (fun p => p.tree false abi) := by
  cases abi <;> rfl

end RegScript.CSource.Clang.Release
