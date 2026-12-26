import VerifierFetch
import Zstd.Paged.DecodeCode

namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

theorem zstd_paged_calls : ZstdOp.Paged.Decode.CallsCode code 6589 := by
  exact ⟨fun _ _ => rfl, by decide +kernel, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, by decide +kernel, fun _ _ => rfl, fun _ _ => rfl,
    by decide +kernel, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
