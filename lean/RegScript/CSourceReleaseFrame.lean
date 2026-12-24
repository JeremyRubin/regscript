import RegScript.CSourceFrontend
import RegScript.CPolicyFrame
import RegScript.ReleaseControl

namespace RegScript.CSource.ReleaseFrame
open Wire

def ifKind : Nat := cEnumValue! "P_IF"

private def expected (kind : UInt8) : UInt8 :=
  if 0x2a ≤ kind.toNat && kind.toNat ≤ 0x2e then
    if kind.toNat ≤ 0x2b then 0 else if kind.toNat = 0x2c then 1 else 2
  else CPolicyFrame.format kind

/-- Reference format for the ordinary switch. The walker handles
IF before calling scan_policy, so IF itself hits the default here. -/
def scanPolicyFormat (kind : UInt8) : UInt8 :=
  if kind.toNat = ifKind then 8 else expected kind

theorem formats (kind : UInt8) : let k := (scanPolicyFormat kind).toNat
    k < 4 ∨ k = 4 ∨ k = 6 ∨ k = 8 := by
  have all : ∀ i : Fin 256, let k := (scanPolicyFormat i.val.toUInt8).toNat
      k < 4 ∨ k = 4 ∨ k = 6 ∨ k = 8 := by decide +kernel
  simpa using all ⟨kind.toNat,kind.toNat_lt⟩

def shape (kind : UInt8) : UInt8 := if kind.toNat = ifKind then 5 else scanPolicyFormat kind

theorem shape_eq (kind : UInt8) : shape kind = expected kind := by
  have t : ∀ i : Fin 256, shape i.val.toUInt8 = expected i.val.toUInt8 := by decide +kernel
  simpa using t ⟨kind.toNat, kind.toNat_lt⟩

def nativePolicy (header kind : UInt8) (args : Bytes) : Option Frame :=
  if let some form := ReleaseSliceFields.policyForm kind then ReleaseSliceFields.frame form [kind] args else
  if ReleaseProduct.handles kind then Wire.fixed (ReleaseProduct.width kind) (kind::args) else
  if header != 0xb0 && CPolicyFrame.requiresZero kind then some .success else
  CPolicyFrame.framed (shape kind).toNat kind args

theorem native_policy_eq (header kind : UInt8) (args : Bytes) :
    nativePolicy header kind args = ReleaseControl.policy header kind args := by
  unfold nativePolicy ReleaseControl.policy
  cases form : ReleaseSliceFields.policyForm kind <;> try rfl
  by_cases product : ReleaseProduct.handles kind <;> simp only [product,if_true,if_false,Bool.false_eq_true]
  rw [shape_eq]
  by_cases word : 0x2a ≤ kind.toNat && kind.toNat ≤ 0x2e
  · have zero : CPolicyFrame.requiresZero kind = false := by
      have t : ∀ i : Fin 256, 0x2a ≤ i.val ∧ i.val ≤ 0x2e →
        CPolicyFrame.requiresZero i.val.toUInt8 = false := by decide +kernel
      simpa using t ⟨kind.toNat, kind.toNat_lt⟩ (by simpa using word)
    simp only [expected, word, if_true, zero, Bool.and_false, Bool.false_eq_true, if_false]
    by_cases small : kind.toNat ≤ 0x2b <;> by_cases one : kind.toNat = 0x2c <;>
      simp [small, one, CPolicyFrame.framed]
  · simp [expected, word, CPolicyFrame.frame_eq]

end RegScript.CSource.ReleaseFrame
