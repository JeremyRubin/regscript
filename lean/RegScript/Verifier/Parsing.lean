import RegScript.CSource.Hash.Parser
import RegScript.CSource.Memory.Parser
import RegScript.CSource.Policy.Parser
import RegScript.CSource.Value.Parser
import RegScript.CSource.Walk.Parser
import RegScript.CSource.Workspace.Parser

namespace RegScript.CSource.Clang
open RestrictedC.Verifier

set_option maxRecDepth 16384

theorem Helpers.imports_read : ∀ x ∈ Helpers.imports, read x.source = some x.program := by
  simp only [Helpers.imports,List.forall_mem_append,and_assoc]
  exact ⟨Helpers.reader_read,Helpers.memory_read,Helpers.banks_read,Helpers.pricing_read⟩

namespace Release

set_option maxHeartbeats 8000000 in
check_clang_table programReader 6 as programReader_read

theorem imports_read : ∀ x ∈ imports, read x.source = some x.program := by
  simp only [imports,List.forall_mem_append,and_assoc]
  exact ⟨programReader_read,walk_read,batch_read,workspace_read,stack_read,
    value_read,policy_read,hash_read⟩

/-- Check the whole verifier, including the functions whose generators
use domain-specific languages. The actual import lists determine the
scope of the proof. -/
theorem verifier_read :
    ∀ x ∈ imports ++ Helpers.imports, read x.source = some x.program :=
  List.forall_mem_append.mpr ⟨imports_read,Helpers.imports_read⟩

/-- The general parser recovers the complete ordered list of programs
from the generator trees. Use one ABI for all normalized records. -/
theorem round_trip :
    (generators.map (fun p => p.tree false layout.val) ++ Helpers.checked).mapM read =
      some (generators.map (Canonical.program layout.val) ++ Helpers.imports.map Imported.program) := by
  have helpers : Helpers.imports.map Imported.source = Helpers.checked :=
    (Imported.plain Helpers.imports (by rfl)).trans Helpers.recovered
  rw [← recovered.2,← recovered.1,← helpers,← List.map_append,← List.map_append]
  exact Imported.read_all verifier_read

end Release
end RegScript.CSource.Clang
