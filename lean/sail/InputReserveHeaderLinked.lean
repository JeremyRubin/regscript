import InputReserveHeaderCode

/-! Bind the header reader, including the three call sites. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

namespace Reservation

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem header_code : HeaderCode code := by
  constructor <;> first | rfl | intro op w; rfl

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
