import RegScript.CPolicyFrame
import RegScript.ReleaseControl

namespace RegScript.CSource.ReleaseFrame
open Wire

/-- The shared policy reader also scans the operations selected by
one-byte control headers. Unassigned kinds take the marker arm. -/
def scanPolicyFormat : UInt8 → UInt8
  | 0 => 4
  | 0x23 => 6
  | 1 | 0x2a | 0x2b => 0
  | 0x0a | 0x0b | 0x11 | 0x12 | 0x13 | 0x15 | 0x1c | 0x1d | 0x1e | 0x1f
  | 0x28 | 0x29 | 0x2c => 1
  | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 0x25 | 0x26 | 0x27 | 0x2d | 0x2e => 2
  | 0x24 => 3
  | _ => 8

theorem formats (kind : UInt8) : let k := (scanPolicyFormat kind).toNat
    k < 4 ∨ k = 4 ∨ k = 6 ∨ k = 8 := by
  have all : ∀ i : Fin 256, let k := (scanPolicyFormat i.val.toUInt8).toNat
      k < 4 ∨ k = 4 ∨ k = 6 ∨ k = 8 := by decide +kernel
  simpa using all ⟨kind.toNat,kind.toNat_lt⟩

private def expected (kind : UInt8) : UInt8 :=
  if 0x2a ≤ kind.toNat && kind.toNat ≤ 0x2e then
    if kind.toNat ≤ 0x2b then 0 else if kind.toNat = 0x2c then 1 else 2
  else CPolicyFrame.format kind

/-- Only ordinary secondary headers reach scan_policy. For those kinds
the reference's destination restriction never applies. -/
theorem native_policy_eq (header kind : UInt8) (args : Bytes)
    (ordinary : ¬ReleaseControl.policyMarker kind.toNat)
    (bank : ¬(0x40 ≤ kind.toNat && kind.toNat ≤ 0xa6))
    (slice : ReleaseSliceFields.policyForm kind = none)
    (product : ¬ReleaseProduct.handles kind) :
    CPolicyFrame.framed (scanPolicyFormat kind).toNat kind args =
      ReleaseControl.policy header kind args := by
  have table : ∀ i : Fin 256, let k := i.val.toUInt8
      ¬ReleaseControl.policyMarker k.toNat →
      ¬(0x40 ≤ k.toNat && k.toNat ≤ 0xa6) →
      ReleaseSliceFields.policyForm k = none → ¬ReleaseProduct.handles k →
      scanPolicyFormat k = expected k ∧ CPolicyFrame.requiresZero k = false := by decide +kernel
  have facts : scanPolicyFormat kind = expected kind ∧ CPolicyFrame.requiresZero kind = false := by
    have h := table ⟨kind.toNat,kind.toNat_lt⟩
    simp only [show kind.toNat.toUInt8 = kind by simp] at h
    exact h ordinary bank slice product
  rw [facts.1]
  simp only [ReleaseControl.policy,slice,product]
  by_cases word : 0x2a ≤ kind.toNat && kind.toNat ≤ 0x2e
  · simp only [expected,word,if_true]
    by_cases small : kind.toNat ≤ 0x2b <;> by_cases one : kind.toNat = 0x2c <;>
      simp [small,one,CPolicyFrame.framed]
  · simp [expected,word,CPolicyFrame.frame_eq,facts.2]

end RegScript.CSource.ReleaseFrame
