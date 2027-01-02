import RegScript.RV.Verifier.Indexed
import ExecStreamFinishCode

/-! Match the rs_extension blocks and call sites against the linked image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem stream_finish_code : ExtensionOp.Stream.FinishCode code 7844 8892 3320 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
