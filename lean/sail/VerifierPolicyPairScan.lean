import VerifierPolicyPair
import ExecPolicyPairScanCode

/-! Check each short-circuit loop against the linked policy body. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_pair_scan : PolicyOp.Pair.ShortCircuit code 4960 := by
  constructor
  case andRight =>
    constructor
    case first =>
      intro op w
      have reverse (b : Nat) (x y : Trace) :
          (if b = 0 then x else y) = (if b ≠ 0 then y else x) := by rw [ite_not]
      simp only [reverse]
      rfl
    case scan => constructor; intros; rfl
    all_goals intros; rfl
  case orRight =>
    constructor
    case scan => constructor; intros; rfl
    all_goals intros; rfl
  case andLoop => constructor; intros; rfl
  case orLoop => constructor; intros; rfl
  all_goals intros; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
