import Verifier
import WalkUnaryRoute

/-! Read the seven SHA streaming starting states directly from the linked image. -/
namespace RegScript.RV64.SailProof
open Verifier

def WalkBatch.Preflight.InitialState.pointer (id : UInt8) := 0x1c942 + 40 * (id.toNat - 16)

def WalkBatch.Preflight.InitialState.bytes (image : List Nat) (row : Nat) :=
  (List.range 40).map fun i => Link.dataBytes (image.drop 0xca2) (40 * row + i)

open WalkBatch.Preflight

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem exec_initial_rom : 0xca2 + 7 * 40 ≤ rodata.length ∧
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
