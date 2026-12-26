import Zstd.Paged.AdvanceCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp.Paged

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_literal_advance : AdvanceCode code (8319+206) (8319+30) 19 20 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem zstd_match_advance : AdvanceCode code (8788+194) (8788+29) 18 8 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
