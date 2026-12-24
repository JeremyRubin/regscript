import WalkExecAssigns
import WalkExecSourceRange

/-! A main may initialize registers with a prefix of resident MOVEs.
  The remaining instructions observe the final register file. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

open ReleaseInterpreter

def MainRange (width : Nat) (dir : ReleaseControl.Directory) :=
  ∃ bs file price n, Assigns width dir.main bs (fun _ => []) file price n ∧
    SourceRange (Tests.sources file (initialBanks dir.banks)) [] 0 bs

theorem MainRange.sources {width : Nat} {dir : ReleaseControl.Directory}
    (ops : SourceRange (initialTest dir) [] 0 dir.main) : MainRange width dir :=
  ⟨_, _, _, _, .done, ops⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
