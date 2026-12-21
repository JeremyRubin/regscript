import RegScript.Verifier.Source.Workspace
import RegScript.CSource.Clang.Verifier

namespace RegScript.CSource.Workspace
open RestrictedC.Verifier RestrictedC.Verifier.Workspace

mutual
  private def strip : Stmt → Stmt
    | .block xs => .block (stripList xs)
    | .branch test yes no => .branch test (strip yes) (strip no)
    | .forLoop init test inc body => .forLoop (strip init) test inc (strip body)
    | s => s
  private def stripList : List Stmt → List Stmt
    | [] => []
    | .comment _ :: rest => stripList rest
    | s :: rest => strip s :: stripList rest
end

def code (p : Program) : Program := {p with body := strip p.body}

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem memory_recovered : Clang.read importedMemory = some (code rsWorkspaceCreateMemory) := by
  rw [rs_workspace_create_memory_source]
  apply Clang.recover <;> rfl

theorem destroy_recovered : Clang.read importedDestroy = some (code rsWorkspaceDestroy) := by
  rw [rs_workspace_destroy_source]
  apply Clang.recover <;> rfl

theorem error_recovered : Clang.read importedError = some (code rsWorkspaceError) := by
  rw [rs_workspace_error_source]
  apply Clang.recover <;> rfl

theorem finish_recovered : Clang.read importedFinish = some (code rsWorkspaceFinish) := by
  rw [rs_workspace_finish_source]
  apply Clang.recover <;> rfl

theorem alloc_recovered : Clang.read importedAlloc = some (code rsWorkspaceAlloc) := by
  rw [rs_workspace_alloc_source]
  apply Clang.recover <;> rfl

theorem overflow_recovered : Clang.read importedOverflow = some (code rsOverflowData) := by
  rw [rs_overflow_data_source]
  apply Clang.recover <;> rfl

end RegScript.CSource.Workspace
