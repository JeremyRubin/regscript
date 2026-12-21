import RegScript.Nano.Admission.ScannedPolicy
import RegScript.Nano.Ordinary.Release
import RegScript.Nano.Walk.Arithmetic
import RegScript.CTimelock

namespace RegScript.NanoBase.ScannedOperands
open VM Wire.CPolicyFrame

/-- The fixed-width policy classes remaining after marker and disabled
opcode checks. The static switch is exhaustive over all 256 kind bytes. -/
inductive FixedOpcode (k : UInt8) : Prop where
  | value (op : OrdinaryRow.Op) (code : k=OrdinaryRow.opcode op)
  | arithmetic (kind : WalkArithmetic.handles k.toNat)
  | argument (code : k=1)
  | hash (code : k=14)
  | timelock (mode : CTimelock.Mode) (code : k=mode.op)
  | depth (code : k=22)
  | pick (take : Bool) (code : k=if take then 24 else 23)
  | toAlt (code : k=25)
  | fromAlt (code : k=26)
  | reserved (high : Bool) (code : k=if high then 31 else 30)
  | schnorr (code : k=36)

private def known (k : UInt8) : Prop :=
  (WalkOrdinary.decode k.toNat).map OrdinaryRow.opcode=some k ∨ WalkArithmetic.handles k.toNat ∨ k=1 ∨ k=14 ∨
    k=17 ∨ k=18 ∨ k=28 ∨ k=29 ∨ k=22 ∨ k=23 ∨ k=24 ∨ k=25 ∨ k=26 ∨ k=30 ∨ k=31 ∨ k=36

private instance (k : UInt8) : Decidable (known k) := inferInstanceAs (Decidable (_ ∨ _))

private theorem fixedSwitch : ∀ i : Fin 256, let k := i.val.toUInt8
    (format k).toNat<4 → k≠12 → k≠13 → k≠15 → known k := by decide +kernel

theorem fixedOpcode (k : UInt8) (shape : (format k).toNat<4) (a : k≠12) (b : k≠13) (c : k≠15) : FixedOpcode k := by
  have cases_ : known k := by
    have found := fixedSwitch ⟨k.toNat,k.toNat_lt⟩
    simpa using found (by simpa using shape) (by simpa using a) (by simpa using b) (by simpa using c)
  rcases cases_ with val|numeric|arg|hash|height|blocks|time|intervals|depth|pick|roll|toAlt|fromAlt|r1|r2|sig
  · obtain ⟨op,_,rfl⟩ := Option.map_eq_some_iff.mp val
    exact .value op rfl
  · exact .arithmetic numeric
  · exact .argument arg
  · exact .hash hash
  · exact .timelock .height height
  · exact .timelock .blocks blocks
  · exact .timelock .time time
  · exact .timelock .intervals intervals
  · exact .depth depth
  · exact .pick false pick
  · exact .pick true roll
  · exact .toAlt toAlt
  · exact .fromAlt fromAlt
  · exact .reserved false r1
  · exact .reserved true r2
  · exact .schnorr sig

end RegScript.NanoBase.ScannedOperands
