import RegScript.CSource.Clang.Declarations
import RegScript.VerifierTrees
import RegScript.WorkspacePrograms

namespace RegScript.RestrictedC.Verifier.Workspace

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem workspace_type : cStruct! "workspace.c" "RsWorkspace" =
    [("external","const RsExternalCells *"),("external_state","void *"),
     ("order","uint16_t[1000]"),("length","uint16_t[1015]"),
     ("error","RsWorkspaceError"),("resident_slots","unsigned int"),
     ("cell_width","unsigned int"),("overflow_capacity","size_t"),
     ("overflow","uint8_t **"),("payload","uint8_t[]")] := rfl

theorem external_type : cStruct! "workspace.c" "RsExternalCells" =
    [("fetch","_Bool (*)(Machine *, const uint8_t *, size_t, RsSpan *)"),
     ("store","_Bool (*)(Machine *, uint8_t *, RsSpan)"),
     ("release_reads","void (*)(RsWorkspace *)"),("finish","void (*)(RsWorkspace *)")] := rfl

def errors := cImplicitEnum! "workspace.c" "RsWorkspaceError"

theorem error_codes : errors =
    ["RS_WORKSPACE_OK","RS_WORKSPACE_ALLOCATION","RS_WORKSPACE_BACKEND","RS_WORKSPACE_INTEGRITY"] := rfl

def stackLimit : Nat := cEnumValue! "RS_STACK_LIMIT"
def registerCount : Nat := cEnumValue! "RS_REGISTERS"
def valueBytes : Nat := cEnumValue! "RS_VALUE_BYTES"

theorem limits : stackLimit = 1000 ∧ registerCount = 15 ∧ valueBytes = 520 := ⟨rfl,rfl,rfl⟩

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
