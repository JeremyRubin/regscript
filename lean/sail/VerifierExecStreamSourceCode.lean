import RegScript.RV.Verifier.Indexed
import ExecStreamSourceCode

/-! Match the rs_extension blocks and call sites against the linked image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem stream_source_code : ExtensionOp.Stream.SourceCode code 7326 3383 3786 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
