import VerifierPolicyPair
import ExecPolicyPairScanCode

/-! Check each short-circuit loop against the linked policy body. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_pair_scan : PolicyOp.Pair.ShortCircuit code 6361 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w; rfl
  · intro op w; rfl
  · constructor <;> intros <;> rfl
  · refine ⟨?_, ?_, ?_⟩
    · intro w; rfl
    · intro op w; rfl
    constructor <;> intros <;> rfl
  · intro w; rfl
  · intro op w; rfl
  · constructor <;> intros <;> rfl
  · refine ⟨?_, ?_, ?_⟩
    · intro w; rfl
    · intro op w; rfl
    constructor <;> intros <;> rfl
  intro op w; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
