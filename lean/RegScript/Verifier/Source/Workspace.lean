import RegScript.CSource.Clang.Declarations
import RegScript.Verifier.Trees
import RegScript.Verifier.Programs.Workspace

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

def importedAlloc := cTree! "workspace.c" "rs_workspace_alloc" ["-D_FORTIFY_SOURCE=0"]

theorem rs_workspace_alloc_source : importedAlloc = rsWorkspaceAlloc.tree false := rfl

def importedMemory := cTree! "workspace.c" "rs_workspace_create_memory" ["-D_FORTIFY_SOURCE=0"]

theorem rs_workspace_create_memory_source : importedMemory = rsWorkspaceCreateMemory.tree false := rfl

def importedOverflow := cTree! "workspace.c" "rs_overflow_data" ["-D_FORTIFY_SOURCE=0"]

theorem rs_overflow_data_source : importedOverflow = rsOverflowData.tree false := rfl

def importedFinish := cTree! "workspace.c" "rs_workspace_finish" ["-D_FORTIFY_SOURCE=0"]

theorem rs_workspace_finish_source : importedFinish = rsWorkspaceFinish.tree false := rfl

def importedDestroy := cTree! "workspace.c" "rs_workspace_destroy" ["-D_FORTIFY_SOURCE=0"]

theorem rs_workspace_destroy_source : importedDestroy = rsWorkspaceDestroy.tree false := rfl

def importedError := cTree! "workspace.c" "rs_workspace_error" ["-D_FORTIFY_SOURCE=0"]

theorem rs_workspace_error_source : importedError = rsWorkspaceError.tree false := rfl

end RegScript.RestrictedC.Verifier.Workspace
