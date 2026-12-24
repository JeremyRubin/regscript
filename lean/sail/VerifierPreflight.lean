import VerifierPackedPolicy
import VerifierWalkIf
import WalkPreflightStep

/-! The linked packed preflight step, including empty ranges. -/
namespace RegScript.RV64.SailProof

open Verifier

theorem walk_preflight : WalkBatch.Preflight.Code text rodata dataAddress walkStart :=
  ⟨⟨walk_headers, ⟨_, walk_scan⟩, ⟨_, _, _, _, walk_operands⟩,
    ⟨_, _, walk_constant⟩, ⟨_, _, _, _, _, walk_effect⟩,
    ⟨_, _, _, _, _, walk_policy⟩, ⟨_, walk_repeat⟩⟩,
    ⟨_, _, walk_if⟩, walk_continuations⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
