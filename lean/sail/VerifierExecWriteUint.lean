import ExecWriteUintCode
import Verifier
import RegScript.RV.Verifier.Indexed

/-! Bind write_uint and its writer call to the release image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem write_uint_code : Uint.Code code 4876 3117 := by
  constructor
  all_goals first | (rw [Indexed.replay_eq]; intros; rfl) |
    (rw [Indexed.direct_eq]; rfl) | (intro op w; rw [Indexed.replay_eq]; rfl)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
