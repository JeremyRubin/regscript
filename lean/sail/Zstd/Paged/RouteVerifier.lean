import VerifierFetch
import Zstd.Paged.RouteCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp.Paged

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_paged_route : Route.Code code 6833 := by
  exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl,fun _ _ => rfl,
    fun _ _ => rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
