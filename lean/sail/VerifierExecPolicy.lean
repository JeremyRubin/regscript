import ExecPolicyReserved
import RegScript.RV.Verifier.Indexed

/-! Bind the policy executor to its checked code and jump table. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_layout : PolicyOp.Layout code 5333 := by
  constructor <;> intro op w <;> simp only [Indexed.replay_eq] <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_exec_entry : PolicyOp.Entry code 5333 := by
  refine ⟨policy_layout, ?_, ?_⟩ <;> intro op w <;> simp only [Indexed.replay_eq] <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_unassigned {domain : Nat → Prop} {m : RAM}
    (rom : Link.Rodata domain dataAddress rodata m) (i : Fin 47)
    (retired : i.val = 30 ∨ i.val = 31) : PolicyOp.Target domain m 5333 i 897 := by
  rcases retired with h | h
  · have eq : i = ⟨30, by decide⟩ := Fin.ext h
    subst i
    exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)
  have eq : i = ⟨31, by decide⟩ := Fin.ext h
  subst i
  exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
