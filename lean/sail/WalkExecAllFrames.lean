import WalkExecAllSteps
import WalkExecBranchResume
import WalkExecRepeatEnd
import WalkExecRepeatSlice

/-! Interpret a release scope as the walker's saved frames and active
  reader. All cursor positions are relative to the same main body. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch Native.Execute

def Scope.saved : Scope → List Saved
  | .root _ _ => []
  | .arm outer stop rest =>
    Conditional.continuation (stop+rest.length) stop :: outer.saved
  | .visit outer start last body rest i =>
    ⟨start+body.length+rest.length, start+body.length, outer.ids.headD 0,
      body.length, last.toNat - i + 1⟩ :: outer.saved

def Scope.reader (k : Scope) (dir : ReleaseControl.Directory) (pos : Nat) (wire : Bytes) : Suspended :=
  ⟨dir.starts.1, pos+wire.length, pos, k.saved.length, false⟩

theorem Scope.main (dir : ReleaseControl.Directory) :
    (Scope.root [] 0).reader dir 0 dir.main = mainReader dir := by
  simp [Scope.reader, Scope.saved, mainReader]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
