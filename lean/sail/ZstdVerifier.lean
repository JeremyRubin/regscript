import VerifierFetch
import ZstdEntry

/-! Check the compact Zstd direct entry against the linked release bytes. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem zstd_entry : ZstdOp.EntryCode code 8532 8570 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, by decide +kernel,
    fun _ _ => rfl, by decide +kernel, fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
