import VerifierFetch
import ZstdFseInitCode

/-! Bind the prologue and its direct call to the linked verifier. -/
namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem zstd_fse_init : Fse.InitCode code 9011 := by
  exact ⟨fun _ _ => rfl, by decide +kernel, fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
