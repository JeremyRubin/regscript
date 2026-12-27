import InputReserveCode
import InputSetupLinked

/-! Checked edges from verify_input to rs_reserve_transaction and back. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_reserve : ReserveCode code inputBase 48 := by
  constructor
  · intro op w; rfl
  · rfl
  · intro op w; rfl
  intro op w; rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
