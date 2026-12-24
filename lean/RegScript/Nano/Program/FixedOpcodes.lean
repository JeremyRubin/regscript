import RegScript.Nano.Admission.ScannedPolicy
import RegScript.Nano.Ordinary.Release
import RegScript.Nano.Walk.Arithmetic

namespace RegScript.NanoBase.ScannedOperands
open VM Wire.CPolicyFrame

/-- Classify only kinds that get past the success and packed slice
checks. The switch is exhaustive over all 256 kind bytes. -/
inductive FixedOpcode (k : UInt8) : Prop where
  | value (op : OrdinaryRow.Op) (code : k=OrdinaryRow.opcode op)
  | arithmetic (kind : WalkArithmetic.handles k.toNat)
  | argument (code : k=1)
  | schnorr (code : k=36)

private def known (k : UInt8) : Prop :=
  (WalkOrdinary.decode k.toNat).map OrdinaryRow.opcode=some k ∨
    WalkArithmetic.handles k.toNat ∨ k=1 ∨ k=36

private instance (k : UInt8) : Decidable (known k) := inferInstanceAs (Decidable (_ ∨ _))

private theorem fixedSwitch : ∀ i : Fin 256, let k := i.val.toUInt8
    ReleaseControl.policyMarker k.toNat=false → ReleaseSliceFields.policyForm k=none →
      ReleaseProduct.handles k=false → (format k).toNat<4 → known k := by decide +kernel

theorem fixedOpcode (k : UInt8) (live : ReleaseControl.policyMarker k.toNat=false)
    (ordinary : ReleaseSliceFields.policyForm k=none) (plain : ReleaseProduct.handles k=false)
    (shape : (format k).toNat<4) : FixedOpcode k := by
  have cases_ : known k := by
    have found := fixedSwitch ⟨k.toNat,k.toNat_lt⟩
    simpa using found (by simpa using live) (by simpa using ordinary) (by simpa using plain) (by simpa using shape)
  rcases cases_ with val|numeric|arg|sig
  · obtain ⟨op,_,rfl⟩ := Option.map_eq_some_iff.mp val
    exact .value op rfl
  · exact .arithmetic numeric
  · exact .argument arg
  · exact .schnorr sig

end RegScript.NanoBase.ScannedOperands
