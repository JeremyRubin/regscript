import ExecSighashFlagCode
import VerifierLeaf

/-! Bind the SIGHASH debit, register source and checked cache slot. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem sighash_flag_code : BaseOp.Sighash.FlagCode code 3851 3281 := by
  refine ⟨fun _ _ => rfl, ?_, fun _ _ => rfl, by decide +kernel, by decide,
    fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  as_aux_lemma => exact fun _ _ => rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
