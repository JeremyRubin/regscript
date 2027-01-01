import RegScript.RV.Verifier.Indexed
import ExecBankStore
import VerifierLeaf

/-! Bind the entire deque_store helper, including the call to memmove. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem storeMove : Replay.callTarget code (3252+49) = some (address 49154) := by
  rw [Indexed.direct_eq]; rfl

theorem bank_store : BankStore.Code code 3252 := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, storeMove⟩⟩
  all_goals first
    | constructor <;> intro op w <;> rw [Indexed.replay_eq] <;> rfl
    | intro op w; rw [Indexed.replay_eq]; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
