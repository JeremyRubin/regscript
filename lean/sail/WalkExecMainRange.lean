import WalkExecFlow

/-! Main starts with an empty register file and the installed banks.
  The path can finish with an updated file or stop at a failed test. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

open ReleaseInterpreter

def MainRange (width : Nat) (dir : ReleaseControl.Directory) :=
  ∃ out, Flow width (initialBanks dir.banks) [] 0 (fun _ => []) dir.main out

theorem MainRange.sources {width : Nat} {dir : ReleaseControl.Directory}
    (ops : SourceRange (initialTest dir) [] 0 dir.main) : MainRange width dir := by
  cases ops with
  | metered paid => exact ⟨_, .metered paid⟩
  | rejected failed => exact ⟨_, .rejected failed⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
