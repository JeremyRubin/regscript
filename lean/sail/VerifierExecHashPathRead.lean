import RegScript.RV.Verifier.Indexed
import ExecHashPathRead

/-! Bind both PATH headers, the two source calls and index decoding. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem hash_path_read : HashOp.PathReadCode code 6982 2548 3595 := by
  refine ⟨⟨?_⟩, ⟨?_, ?_⟩, ⟨?_⟩,
    ⟨?_, ?_⟩, ⟨?_⟩, ⟨?_, ?_⟩, ⟨?_⟩,
    ⟨?_, ⟨?_, ?_⟩, ⟨?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ⟨?_⟩, ?_, ?_, ⟨?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
