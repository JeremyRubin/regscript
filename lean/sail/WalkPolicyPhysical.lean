import WalkPolicyRoutes

/-! Relate each packed selector to the physical frame used by preflight.
  The fallback uses the five word operations of the release format. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace PackedPolicy

open CSource.ReleaseFrame

variable {b k : UInt8} {bs : List UInt8}

private theorem other (family : b.toNat / 16 = 11) :
    b ≠ 0x50 ∧ b ≠ 0x5c ∧ b ≠ 0x5d ∧ b ≠ 0x5e ∧ b ≠ 0x53 :=
  no_control (by rw [family]; decide)

theorem empty (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    (family : b.toNat / 16 = 11) : ReleaseRange.physical ReleaseControl.frame dir current depth b [] = none := by
  obtain ⟨_, c, d, e, branch⟩ := other family
  simp [ReleaseRange.physical, ReleaseControl.frame, family, c, d, e, branch]

theorem marker (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    (family : b.toNat / 16 = 11) (go : target k = 154) :
    ReleaseRange.physical ReleaseControl.frame dir current depth b (k::bs) = some .success := by
  obtain ⟨_, c, d, e, branch⟩ := other family
  have mark : ReleaseControl.policyMarker k.toNat = true :=
    (show ∀ i : Fin 256, target (UInt8.ofFin i) = 154 →
      ReleaseControl.policyMarker i.val = true
      by decide +kernel) k.toFin go
  simp [ReleaseRange.physical, ReleaseControl.frame, family, c, d, e, branch, mark]
  rfl

theorem policyFrame (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    (family : b.toNat / 16 = 11) (valid : target k = 390 ∨ target k = 384 ∨ target k = 621) :
    ReleaseRange.physical ReleaseControl.frame dir current depth b (k::bs) = ReleaseControl.policy b k bs := by
  obtain ⟨_, c, d, e, branch⟩ := other family
  have facts : ReleaseControl.policyMarker k.toNat = false ∧ ¬ (64 ≤ k.toNat ∧ k.toNat ≤ 166) :=
    (show ∀ i : Fin 256, let t := target (UInt8.ofFin i)
      (t = 390 ∨ t = 384 ∨ t = 621) →
        ReleaseControl.policyMarker i.val = false ∧ ¬ (64 ≤ i.val ∧ i.val ≤ 166)
      by decide +kernel) k.toFin valid
  cases eq : ReleaseControl.policy b k bs <;>
    simp [ReleaseRange.physical, ReleaseControl.frame, family, c, d, e, branch, facts.1,
      facts.2, eq] <;> rfl

theorem standard (go : target k = 621) :
    ReleaseControl.policy b k bs = Wire.CPolicyFrame.framed (scanPolicyFormat k).toNat k bs := by
  have facts : ¬ReleaseControl.policyMarker k.toNat ∧ ¬(64 ≤ k.toNat && k.toNat ≤ 166) ∧
      ReleaseSliceFields.policyForm k = none ∧ ¬ReleaseProduct.handles k :=
    (show ∀ i : Fin 256, let n := UInt8.ofFin i
      target n = 621 → ¬ReleaseControl.policyMarker n.toNat ∧ ¬(64 ≤ n.toNat && n.toNat ≤ 166) ∧
        ReleaseSliceFields.policyForm n = none ∧ ¬ReleaseProduct.handles n by decide +kernel) k.toFin go
  exact (native_policy_eq b k bs facts.1 facts.2.1 facts.2.2.1 facts.2.2.2).symm

theorem product_frame (go : target k = 384) :
    ReleaseControl.policy b k bs = Wire.fixed (ReleaseProduct.width k) (k::bs) := by
  have facts : ReleaseSliceFields.policyForm k = none ∧ ReleaseProduct.handles k = true :=
    (show ∀ i : Fin 256, let n := UInt8.ofFin i
      target n = 384 → ReleaseSliceFields.policyForm n = none ∧ ReleaseProduct.handles n = true
      by decide +kernel) k.toFin go
  simp [ReleaseControl.policy, facts.1, facts.2]

theorem cases_target (k : UInt8) :
    target k = 390 ∨ target k = 384 ∨ target k = 565 ∨ target k = 154 ∨ target k = 621 := by
  unfold target
  repeat' first | split | decide

end PackedPolicy

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
