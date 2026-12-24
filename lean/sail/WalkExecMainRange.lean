import WalkExecAssigns
import WalkExecSourceRange

/-! A main may initialize registers with a prefix of literal MOVEs.
  The remaining instructions observe the final register file. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

open ReleaseInterpreter

def MainRange (dir : ReleaseControl.Directory) :=
  ∃ bs file n, Assigns dir.main bs (fun _ => []) file n ∧
    SourceRange (Tests.sources file (initialBanks dir.banks)) [] 0 bs

theorem MainRange.sources {dir : ReleaseControl.Directory}
    (ops : SourceRange (initialTest dir) [] 0 dir.main) : MainRange dir :=
  ⟨_, _, _, .done, ops⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
