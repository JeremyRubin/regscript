import Execution.Audit

/-! Stack bounds below the deque frame for linked instruction bodies.
  Expose the sums to omega so the stack proof checks each component. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

-- TAPBRANCH enters the SHA-256 update loop below the walk step,
-- rs_extension, tapbranch and rs_sha256_resume.
scoped notation "writerDepth" => (112 + 3904 + 272 + 288 + 432 : Nat)
-- Reserve 64 bytes below any such caller. The cell writer uses 48.
scoped notation "execStackDepth" => (writerDepth + 64 : Nat)
-- verify_input also allocates the deque frame above rs_walk_step.
scoped notation "inputStackDepth" => (22576 + execStackDepth : Nat)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
