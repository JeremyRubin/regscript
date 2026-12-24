import VerifierLeaf
import ExecPolicyRun

/-! Bind the policy executor to its checked code and jump table. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_layout : PolicyOp.Layout code 6361 := by
  constructor <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_exec_entry : PolicyOp.Entry code 6361 := by
  refine ⟨policy_layout, ?_, ?_⟩ <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_reserved : PolicyOp.Reserved code 6361 3198 := by
  constructor
  · intro op w; rfl
  · decide +kernel
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_reserve_code : PolicyOp.ReserveCode text rodata dataAddress 6361 3198 := by
  refine ⟨policy_exec_entry, policy_reserved, take_leaf, ?_⟩
  intro domain m rom i selected
  rcases selected with h | h
  · have eq : i = ⟨30, by decide⟩ := Fin.ext h
    subst i
    exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)
  have eq : i = ⟨31, by decide⟩ := Fin.ext h
  subst i
  exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
