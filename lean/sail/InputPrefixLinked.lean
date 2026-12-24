import VerifierPooled
import InputPrefixCall

/-! Bind both the public pooled call and the shared verifier prefix to
  the linked release instructions. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_prefix : Input.PrefixCode code inputBase := by
  constructor <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_pooled_prefix : Input.PooledPrefixCode code inputBase := by
  constructor <;> first | (intro op w; rfl) | decide +kernel

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
