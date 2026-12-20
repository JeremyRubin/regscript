import RegScript.CSource.Workspace.Recover
import RegScript.Verifier.Recovery

namespace RegScript.CSource.Clang.Release

set_option maxRecDepth 16384

/-- The workspace reader already runs the general parser. Reuse its
proofs and check the record and position of each function here. -/
theorem workspace_read : ∀ x ∈ workspace, read x.source = some x.program := by
  simp only [workspace,List.forall_mem_cons]
  exact ⟨Workspace.alloc_recovered,Workspace.memory_recovered,Workspace.overflow_recovered,
    Workspace.finish_recovered,Workspace.destroy_recovered,Workspace.error_recovered,by simp⟩

end RegScript.CSource.Clang.Release
