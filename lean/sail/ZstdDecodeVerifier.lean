import RegScript.RV.Verifier.Indexed
import ZstdPC
import ZstdDecode
import VerifierFetch
import RegScript.RVLeaves

/-! Check both call targets and the read_prefix leaf against the bytes
  used for instruction fetch in the linked release image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem zstd_prefix : Link.Leaf text ZstdPC.readPrefix readPrefixBytes :=
  ⟨verifier_image, by decide +kernel⟩

theorem zstd_decode : ZstdOp.DecodeCode code ZstdPC.decode ZstdPC.readPrefix := by
  constructor
  all_goals first | (intro op w; rw [Indexed.replay_eq]; rfl) | (rw [Indexed.direct_eq]; rfl)

theorem zstd_resident : ZstdOp.ResidentCode code ZstdPC.decode ZstdPC.block := by
  constructor
  all_goals first | (intro op w; rw [Indexed.replay_eq]; rfl) | (rw [Indexed.direct_eq]; rfl)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
