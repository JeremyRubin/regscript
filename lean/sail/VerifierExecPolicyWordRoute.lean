import ExecPolicyWordRoute
import VerifierExecPolicy
import RegScript.RV.Verifier.Indexed

/-! Check the six jump-table entries and the two word tests. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_word_route : PolicyOp.Words.Route text rodata dataAddress 5693 := by
  refine ⟨?_, ?_, ?_⟩
  · intro domain m rom i cases
    have split : i = 1 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 := by
      simp only [Fin.ext_iff]
      omega
    rcases split with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)
  · intro w
    rw [← show code = loadLinked text 0 from rfl, Indexed.replay_eq]
    change (if w 18 = 43 then _ else _) = _
    split <;> rfl
  intro w
  rw [← show code = loadLinked text 0 from rfl, Indexed.replay_eq]
  change (if w 18 ≠ 42 then _ else _) = _
  split <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
