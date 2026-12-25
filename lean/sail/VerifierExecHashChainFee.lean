import ExecHashChainFeeCode
import VerifierLeaf

/-! Bind the CHAIN prefix sum, validation, price and debit to the release. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem hash_chain_fee : HashOp.ChainFeeCode code 7722 := by
  -- Let the kernel discard the reduction cache between the longer blocks.
  refine ⟨⟨fun _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    ?_, ?_, fun _ _ => rfl, ?_, fun _ _ => rfl⟩
  all_goals as_aux_lemma => exact fun _ _ => rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
