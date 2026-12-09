import RegScript.CSourceFrontend
import RegScript.CPolicyFrame

namespace RegScript.CSource
open Wire

/-- Canonical Clang rendering of a fall-through switch with a false default. -/
private def zeroSwitchDecl (cases : List (String × Nat)) : String :=
  "static _Bool requires_zero_destination(unsigned int kind) {\n    switch (kind) {\n" ++
  String.join (cases.map (fun c => "      case " ++ c.1 ++ ":\n")) ++
  "        return 1;\n      default:\n        return 0;\n    }\n}"

local macro "policyConstant!" label:str : term => `(($label, cEnumValue! $label))

private def policyConstants : List (String × Nat) := [
  policyConstant! "P_IF", policyConstant! "P_VERIFY",
  policyConstant! "P_SIGSITE", policyConstant! "P_TOALT",
  policyConstant! "P_LOADCURVE", policyConstant! "P_ABS_HEIGHT",
  policyConstant! "P_REL_BLOCKS", policyConstant! "P_ABS_TIME",
  policyConstant! "P_REL_TIME512", policyConstant! "P_RES1",
  policyConstant! "P_RES2"]

/-- A switch whose complete definition and case values come from the C translation unit. -/
private structure ZeroSwitch (decl : String) where
  cases : List (String × Nat)
  source_eq : decl = zeroSwitchDecl cases

private def imported : ZeroSwitch (cFunction! "requires_zero_destination") :=
  ⟨policyConstants, by decide +kernel⟩

/-- C switch evaluation on the unsigned policy selector supplied by the walker. -/
def requiresZero (kind : UInt8) : Bool := imported.cases.any (·.2 == kind.toNat)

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

end RegScript.CSource
