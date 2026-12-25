import InputDebit
import VerifierInput
import VerifierPreflight

/-! Bind the program cost test and both branches to the release image. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_debit : Input.DebitCode code inputBase (routineScanSite-365) 3151 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, by decide +kernel,
    fun _ _ => rfl, by decide +kernel, fun _ _ => rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
