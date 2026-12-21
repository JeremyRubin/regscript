import Lean.Util.CollectAxioms
import RegScript.Verifier.Imports
import RegScript.Verifier.Projection

/-! Reconstruct the release IR from Clang, then compare it directly
with the generator programs in the same order. -/
namespace RegScript.CSource.Clang.Release
open RestrictedC.Verifier

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Keep the checked ABI witness available for comparison with Zstd. -/
def layout : { abi : WordABI //
    imports.map Imported.program = generators.map (Canonical.program abi) } := by
  first | exact ⟨.ullong,rfl⟩ | exact ⟨.ulong,rfl⟩

/-- The same ABI must explain the normalized records and the typed trees
of the original generators, before normalization. -/
theorem recovered :
    imports.map Imported.program = generators.map (Canonical.program layout.val) ∧
    imports.map Imported.source = generators.map (fun p => p.tree false layout.val) := by
  refine ⟨layout.property, ?_⟩
  calc
    _ = (imports.map Imported.program).map (fun p => p.tree false) :=
      Imported.plain imports (by rfl)
    _ = (generators.map (Canonical.program layout.val)).map (fun p => p.tree false) :=
      congrArg (List.map fun p : Program => p.tree false) layout.property
    _ = _ := normalize_preserves_trees layout.val

open Lean in
run_cmd do
  for ax in ← collectAxioms ``recovered do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in verifier recovery"

end RegScript.CSource.Clang.Release
