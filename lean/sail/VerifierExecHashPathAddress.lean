import RegScript.RV.Verifier.Indexed
import ExecHashPathAddress

/-! Bind both PATH serialization loops to the linked release image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem hash_path_address : HashOp.PathAddressCode code 6982 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals try unfold HashOp.AddressLoop
  all_goals intros; rw [Indexed.replay_eq]; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
