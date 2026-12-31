import RegScript.CSource.Clang.Canonical
import RegScript.CSource.Clang.Table
import RegScript.Verifier.Programs.Reduction

namespace RegScript.CSource.Clang.Reduction
open RestrictedC.Verifier.Reduction

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def imports := cPrograms! "values.c"
  ["byte_distance", "byte_popcount", "reduce_l1", "reduce_l0", "reduce_l2sq",
   "reduce_linf", "reduce_dot", "reduce_hamming", "rs_reduce"]

theorem recovered (abi : RestrictedC.Verifier.WordABI) :
    imports.map Imported.program = programs.map (Canonical.program abi) ∧
    imports.map Imported.source = programs.map (fun p => p.tree false abi) := by
  cases abi <;> exact ⟨rfl,rfl⟩

check_clang_table imports 9 as imports_read

end RegScript.CSource.Clang.Reduction
