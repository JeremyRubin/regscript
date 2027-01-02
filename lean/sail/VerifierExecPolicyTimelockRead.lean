import ExecPolicyTimelockRead
import VerifierExecPolicy
import RegScript.RV.Verifier.Indexed

/-! Check the four jump table entries and their common operand call. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_timelock_read : PolicyOp.Timelock.ReadCode text rodata dataAddress 5693 3764 := by
  constructor
  · intro domain m rom i selected
    obtain ⟨i, bound⟩ := i
    change i = 17 ∨ i = 18 ∨ i = 28 ∨ i = 29 at selected
    rcases selected with rfl | rfl | rfl | rfl <;>
      exact PolicyOp.Target.ofData rom (by dsimp only; decide +kernel)
        (by dsimp only; decide +kernel) (by decide)
  constructor <;> intros <;>
      first | (rw [← show code = loadLinked text 0 from rfl, Indexed.replay_eq] <;> rfl)
            | (rw [← show code = loadLinked text 0 from rfl, Indexed.direct_eq] <;> rfl)
            | decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
