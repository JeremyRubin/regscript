import VerifierLeaf
import PolicyScan

/-! Bind scan_policy to the release instruction and data images. -/
namespace RegScript.RV64.SailProof

open Verifier

def policyStart : Nat := 2114

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_entry : Policy.Entry code policyStart := by
  constructor <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_table {domain : Nat → Prop} {m : RAM}
    (rom : Link.Rodata domain dataAddress rodata m) :
    Policy.Table domain policyStart m :=
  Policy.Table.of_rodata rom (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_exit : Policy.Exit text policyStart := by
  refine ⟨verifier_image, ?_, ?_, ?_, ?_⟩ <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_skip : Policy.Skip text policyStart 2305 := by
  refine ⟨policy_exit, take_leaf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (intro op w; rfl) | decide +kernel

def policyCompact : Nat := 2392

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_literal : Policy.Literal text policyStart policyCompact := by
  refine ⟨⟨compact_leaf, by decide +kernel, ?_⟩, ?_, ?_⟩
  · intro w; rfl
  all_goals intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_curve : Policy.Curve text policyStart 2323 policyCompact := by
  refine ⟨⟨⟨compact_leaf, by decide +kernel, ?_⟩, ?_, ?_⟩,
    byte_leaf, ?_, by decide +kernel, ?_, ?_, ?_⟩
  all_goals first | (intro op w; rfl) | (intro w; rfl)

theorem policy_scan :
    Policy.Scanner text rodata dataAddress policyStart 2323 policyCompact 2305 :=
  ⟨policy_entry, policy_table, policy_skip, policy_literal, policy_curve⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
