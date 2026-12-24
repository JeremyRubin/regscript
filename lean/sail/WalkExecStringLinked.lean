import WalkExecStringCode
import WalkExecConstantLinked

/-! Bind the string debit, writer call and result branch to walk_step. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch.Preflight

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem exec_string : StringCode code walkStart 4027 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, by decide +kernel, fun _ => rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
