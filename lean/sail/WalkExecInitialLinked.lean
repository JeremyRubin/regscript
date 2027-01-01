import WalkExecInitialState
import WalkExecConstantLinked

/-! The execution path of rs_initial_state and its writer call. -/
namespace RegScript.RV64.SailProof

open Verifier WalkBatch.Preflight

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem exec_initial : InitialState.Code code walkStart 3117 := by
  constructor
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · rw [Indexed.direct_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl

def WalkBatch.Preflight.InitialState.bytes (image : List Nat) (row : Nat) :=
  (List.range 40).map fun i => Link.dataBytes (image.drop 0xc8e) (40 * row + i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem exec_initial_rom : 0xc8e + 7 * 40 ≤ rodata.length ∧
    ∀ j : Fin 7, Extensions.initialStates[j.val]? =
      some (InitialState.bytes rodata j.val) := by
  refine ⟨by decide +kernel, ?_⟩
  rintro ⟨j, h⟩
  change Extensions.initialStates[j]? = some (InitialState.bytes rodata j)
  have slots : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases slots with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals as_aux_lemma => decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
