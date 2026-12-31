import RegScript.RV.Verifier.Indexed
import ExecShaResumeCode

/-! Match the rs_sha256_resume blocks and call sites against the linked image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem sha_resume_code : ExtensionOp.Sha.Resume.Code code 8391 8187 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  case refine_36 => unfold Link.Epilogue; intros; simp only [Indexed.replay_eq]; rfl
  all_goals intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
