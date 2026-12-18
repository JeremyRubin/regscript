import RegScript.VerifierTrees
import RegScript.WorkspacePrograms

namespace RegScript.RestrictedC.Verifier.Workspace

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem rs_workspace_alloc_source :
    cTree! "workspace.c" "rs_workspace_alloc" ["-D_FORTIFY_SOURCE=0"] =
      rsWorkspaceAlloc.tree false := rfl

theorem rs_workspace_create_memory_source :
    cTree! "workspace.c" "rs_workspace_create_memory" ["-D_FORTIFY_SOURCE=0"] =
      rsWorkspaceCreateMemory.tree false := rfl

theorem rs_overflow_data_source :
    cTree! "workspace.c" "rs_overflow_data" ["-D_FORTIFY_SOURCE=0"] =
      rsOverflowData.tree false := rfl

theorem rs_workspace_finish_source :
    cTree! "workspace.c" "rs_workspace_finish" ["-D_FORTIFY_SOURCE=0"] =
      rsWorkspaceFinish.tree false := rfl

theorem rs_workspace_destroy_source :
    cTree! "workspace.c" "rs_workspace_destroy" ["-D_FORTIFY_SOURCE=0"] =
      rsWorkspaceDestroy.tree false := rfl

theorem rs_workspace_error_source :
    cTree! "workspace.c" "rs_workspace_error" ["-D_FORTIFY_SOURCE=0"] =
      rsWorkspaceError.tree false := rfl

end RegScript.RestrictedC.Verifier.Workspace
