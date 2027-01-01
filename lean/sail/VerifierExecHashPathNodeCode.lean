import RegScript.RV.Verifier.Indexed
import ExecHashPathNodeCode

/-! Bind PATH's address capacity check and its node and sibling calls. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem hash_path_node : HashOp.PathNodeCode code 6631 3392 2327 := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_⟩, ?_,
    ?_, ?_, ⟨?_⟩, ?_, ?_, ?_, ⟨?_⟩⟩
  all_goals intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
