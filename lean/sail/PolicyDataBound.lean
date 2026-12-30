import PolicyDataLiteral
import PolicyDataRelease
import VerifierSourceData
import VerifierPaymentRoute
import VerifierCellWrite

/-! Bind the complete literal-to-register path to the linked release. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_move_linked : PolicyOp.Move.Linked text rodata 4960 3539 3370 3095 3104 :=
  ⟨verifier_image, policy_move_handler, source_code, source_data,
    batch_register, cell_layout, cell_select, cell_resident, cell_shadow⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
