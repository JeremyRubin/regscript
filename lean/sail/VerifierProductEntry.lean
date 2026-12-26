import Verifier
import ExecProductEntryCode

/-! The release packed-product frame, high destinations and debit. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem product_entry : ProductOp.EntryCode code 4482 2234 := by
  refine ⟨⟨?_, fun _ _ => rfl, ?_⟩, ?_, ?_, rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
  all_goals as_aux_lemma => exact fun _ _ => rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
