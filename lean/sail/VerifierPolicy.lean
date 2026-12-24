import VerifierWalkConstant
import PolicyScan

/-! Bind scan_policy to the release instruction and data images. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_entry : Policy.Entry code (walkStart+679) := by
  constructor <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_table {domain : Nat → Prop} {m : RAM}
    (rom : Link.Rodata domain dataAddress rodata m) :
    Policy.Table domain (walkStart+679) m :=
  Policy.Table.of_rodata rom (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_exit : Policy.Exit text (walkStart+679) := by
  refine ⟨base_scan.byte.toImage, ?_, ?_, ?_, ?_⟩ <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_skip : Policy.Skip text (walkStart+679) baseSite.take := by
  refine ⟨policy_exit, base_scan.take, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (intro op w; rfl) | decide +kernel

def policyCompact : Nat := 3285

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_literal : Policy.Literal text (walkStart+679) policyCompact := by
  refine ⟨⟨walk_constant.leaf, by decide +kernel, ?_⟩, ?_, ?_⟩
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_curve : Policy.Curve text (walkStart+679) baseSite.byte policyCompact := by
  refine ⟨⟨⟨walk_constant.leaf, by decide +kernel, ?_⟩, ?_, ?_⟩,
    base_scan.byte, ?_, by decide +kernel, ?_, ?_, ?_⟩
  all_goals first | (intro op w; rfl) | (intro w; rfl)

theorem policy_scan :
    Policy.Scanner text rodata dataAddress (walkStart+679) baseSite.byte policyCompact baseSite.take :=
  ⟨policy_entry, policy_table, policy_skip, policy_literal, policy_curve⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
