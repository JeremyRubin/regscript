import WalkExecConstantTag
import VerifierWalkConstant
import VerifierExecEffect

/-! Literal constants share the direct policy call at offset 536.
  Assigned IDs instead fall through the bound check to the debit. -/
namespace RegScript.RV64.SailProof

open Verifier WalkBatch.Preflight

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem exec_constant : ConstantCode text walkStart 6361 :=
  ⟨⟨_, _, walk_constant⟩, by intro op w; rfl, exec_effect.call, by intro op w; rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
