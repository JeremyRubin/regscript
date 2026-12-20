import RegScript.CSource.Header.Predicates
import RegScript.CSourceFrontend
import RegScript.CPolicyFrame
import RegScript.ReleaseControl

namespace RegScript.CSource.ReleaseFrame
open Wire

open RestrictedC.Verifier

private def resolve (file : String) (names : List String) : IO (List (String × Nat)) :=
  names.mapM fun name => do return (name, ← clangEnum name file)

elab "zeroLabels!" : term => do
  let some cases := HeaderPredicate.zero Walk.importedRequiresZeroDestination
    | throwError "expected zero-destination switch"
  let names ← cases.mapM fun decl => do
    let some label := decl.dropPrefix? "DeclRefExpr EnumConstantDecl "
      | throwError "expected enum constant in zero-destination switch"
    let some name := label.toString.dropSuffix? ":int"
      | throwError "expected int label in zero-destination switch"
    return name.toString
  return Lean.toExpr (← resolve (← Lean.getFileName) names)

private def policyConstants : List (String × Nat) := zeroLabels!

theorem zero_switch : HeaderPredicate.zero Walk.importedRequiresZeroDestination =
    some (policyConstants.map fun label => "DeclRefExpr EnumConstantDecl " ++ label.1 ++ ":int") := by rfl

/-- The nested labels share a true return and the default returns false. -/
def requiresZero (kind : UInt8) : Bool := policyConstants.any (·.2 == kind.toNat)

/-- Every wire selector agrees with the specification's zero-destination requirement. -/
theorem requiresZero_eq (kind : UInt8) : requiresZero kind = CPolicyFrame.requiresZero kind := by
  have all : ∀ i : Fin 256, requiresZero i.val.toUInt8 = CPolicyFrame.requiresZero i.val.toUInt8 := by
    decide +kernel
  simpa using all ⟨kind.toNat, kind.toNat_lt⟩

/-- The scanner's policy-marker guard can use the production source predicate. -/
theorem policyFrame_eq (header kind : UInt8) (args : Bytes) :
    policyFrame header (kind :: args) =
      if header != 0xb0 && requiresZero kind then some .success else
        CPolicyFrame.framed (CPolicyFrame.format kind).toNat kind args := by
  rw [requiresZero_eq, CPolicyFrame.frame_eq]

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
    k < 4 ∨ k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
  have all : ∀ i : Fin 256, let k := (scanPolicyFormat i.val.toUInt8).toNat
      k < 4 ∨ k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by decide +kernel
  simpa using all ⟨kind.toNat,kind.toNat_lt⟩

def shape (kind : UInt8) : UInt8 := if kind.toNat = ifKind then 5 else scanPolicyFormat kind

theorem shape_eq (kind : UInt8) : shape kind = expected kind := by
  have t : ∀ i : Fin 256, shape i.val.toUInt8 = expected i.val.toUInt8 := by decide +kernel
  simpa using t ⟨kind.toNat, kind.toNat_lt⟩

def nativePolicy (header kind : UInt8) (args : Bytes) : Option Frame :=
  if header != 0xb0 && requiresZero kind then some .success else
  CPolicyFrame.framed (shape kind).toNat kind args

theorem native_policy_eq (header kind : UInt8) (args : Bytes) :
    nativePolicy header kind args = ReleaseControl.policy header kind args := by
  unfold nativePolicy ReleaseControl.policy
  rw [shape_eq, requiresZero_eq]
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
