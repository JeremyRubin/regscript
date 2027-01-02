import RegScript.RV.Verifier.Indexed
import ExecHashChainFeeCode

/-! Bind the CHAIN prefix sum, validation, price and debit to the release. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem hash_chain_fee : HashOp.ChainFeeCode code 6982 := by
  -- Let the kernel discard the reduction cache between the longer blocks.
  refine ⟨⟨?_⟩, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
