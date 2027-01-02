import ExecSighashCacheCode
import VerifierLeaf
import RegScript.RV.Verifier.Indexed

/-! Bind the SIGHASH cache branches to rs_base_op in the release image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem sighash_cache_code : BaseOp.Sighash.CacheCode code 4483 := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
