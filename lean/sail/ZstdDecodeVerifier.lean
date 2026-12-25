import ZstdDecode
import VerifierFetch
import RegScript.RVLeaves

/-! Check both call targets and the read_prefix leaf against the bytes
  used for instruction fetch in the linked release image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem zstd_prefix : Link.Leaf text 6462 readPrefixBytes :=
  ⟨verifier_image, by decide +kernel⟩

theorem zstd_decode : ZstdOp.DecodeCode code 6589 6462 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, by decide +kernel,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem zstd_resident : ZstdOp.ResidentCode code 6589 6833 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, by decide +kernel, fun _ _ => rfl, fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
