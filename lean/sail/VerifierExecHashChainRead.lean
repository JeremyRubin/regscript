import RegScript.RV.Verifier.Indexed
import ExecHashChainRead

/-! Bind CHAIN's header, seed and digit reads, index loop and segment call. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem hash_chain_read : HashOp.ChainReadCode code 6982 2548 3595 2530 3850 := by
  refine ⟨⟨?_⟩, ⟨?_, ?_⟩,
    ⟨?_⟩, ⟨?_, ?_⟩,
    ⟨?_⟩, ⟨?_, ?_⟩, ⟨?_⟩,
    ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_⟩,
    ?_, ?_, ?_, ?_, ⟨?_⟩, ?_, ?_, ?_, ?_, ⟨?_⟩,
    ⟨?_, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  all_goals intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
