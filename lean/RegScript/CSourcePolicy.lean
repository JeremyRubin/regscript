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

private inductive Format where
  | fixed (arity : UInt8) | curve | literal | site | marker

private def Format.code : Format → UInt8
  | .fixed n => n | .literal => 4 | .curve => 6 | .site => 7 | .marker => 8

private def Format.lines : Format → List String
  | .fixed n => ["        arity = " ++ toString n.toNat ++ ";", "        break;"]
  | .literal => ["        return rs_compact(r, &n) && skip_literal(r, n) ? COMPLETE : INVALID;"]
  | .site => [
    "        return rs_byte(r, &selector) && (selector != SIGSITE_SAVE || rs_take(r, 1, ((void *)0))) ? COMPLETE : INVALID;"]
  | .curve => [
    "        if (!rs_byte(r, &width))", "            return INVALID;",
    "        if (width)", "            return rs_take(r, 6U * width, ((void *)0)) ? COMPLETE : INVALID;",
    "        if (!rs_compact(r, &n))", "            return INVALID;",
    "        return n <= 1 ? COMPLETE : SUCCESS_MARKER;"]
  | .marker => ["        return SUCCESS_MARKER;"]

private structure Group where
  labels : List (String × Nat)
  format : Format

private def Group.lines (g : Group) : List String :=
  g.labels.map (fun l => "      case " ++ l.1 ++ ":") ++ g.format.lines

private def renderScan (groups : List Group) : List String :=
  ["static Outcome scan_policy(Reader *r, unsigned int kind) {", "    uint64_t n;",
   "    uint8_t width, selector;", "    unsigned int arity;", "    switch (kind) {"] ++
  groups.flatMap Group.lines ++ ["      default:"] ++ Format.marker.lines ++
  ["    }", "    return rs_take(r, arity, ((void *)0)) ? COMPLETE : INVALID;", "}"]

private def scanCases : List Group := [
  ⟨[policyConstant! "P_LOADCURVE"], .curve⟩,
  ⟨[policyConstant! "P_CONST"], .literal⟩,
  ⟨[policyConstant! "P_SIGSITE"], .site⟩,
  ⟨[policyConstant! "P_ARG", policyConstant! "P_DEPTH", policyConstant! "P_FROMALT"], .fixed 0⟩,
  ⟨[policyConstant! "P_TRUTH", policyConstant! "P_NOT", policyConstant! "P_SIZE",
    policyConstant! "P_RIPEMD160", policyConstant! "P_SHA1", policyConstant! "P_HASH256",
    policyConstant! "P_HASH160", policyConstant! "P_VERIFY", policyConstant! "P_MOVE",
    policyConstant! "P_PEEK", policyConstant! "P_TAKE", policyConstant! "P_TOALT",
    policyConstant! "P_ABS_HEIGHT", policyConstant! "P_REL_BLOCKS", policyConstant! "P_ABS_TIME",
    policyConstant! "P_REL_TIME512", policyConstant! "P_RES1", policyConstant! "P_RES2",
    policyConstant! "P_INVERT", policyConstant! "P_BYTEREV"], .fixed 1⟩,
  ⟨[policyConstant! "P_EQUAL", policyConstant! "P_ADD", policyConstant! "P_SUB",
    policyConstant! "P_NUMEQUAL", policyConstant! "P_LT", policyConstant! "P_BOOLAND",
    policyConstant! "P_BOOLOR", policyConstant! "P_XOR", policyConstant! "P_OR",
    policyConstant! "P_AND"], .fixed 2⟩,
  ⟨[policyConstant! "P_BIP340SCHNORR", policyConstant! "P_MUL"], .fixed 3⟩]

private structure ScanSwitch (decl : List String) where
  groups : List Group
  source_eq : decl = renderScan groups

private def scanSwitch : ScanSwitch (cFunctionLines! "scan_policy") := ⟨scanCases, by decide +kernel⟩

def ifKind : Nat := cEnumValue! "P_IF"

private theorem ifKind_eq : ifKind = 0x14 := rfl

/-- Format selected by the complete ordinary policy switch. The enclosing
walk_header handles IF separately. This observation classifies a selected
branch; the effects of its Reader calls are a separate obligation. -/
def scanPolicyFormat (kind : UInt8) : UInt8 :=
  ((scanSwitch.groups.find? fun g => g.labels.any (·.2 == kind.toNat)).map Group.format).getD .marker |>.code

theorem scanPolicyFormat_eq (kind : UInt8) (ordinary : kind.toNat ≠ ifKind) :
    scanPolicyFormat kind = CPolicyFrame.format kind := by
  have check : ∀ i : Fin 256, i.val.toUInt8 ≠ 0x14 →
      scanPolicyFormat i.val.toUInt8 = CPolicyFrame.format i.val.toUInt8 := by decide +kernel
  have other : kind ≠ 0x14 := by
    intro eq
    apply ordinary
    rw [eq, ifKind_eq]
    rfl
  simpa using check ⟨kind.toNat, kind.toNat_lt⟩ (by simpa using other)

/-- Use the production destination test and format choice at the wire
boundary for every ordinary policy selector and operand tail. -/
theorem frame_of_scanPolicy (header kind : UInt8) (args : Bytes) (ordinary : kind.toNat ≠ ifKind)
    (family : header.toNat / 16 = 11) :
    frame header (kind :: args) =
      if header != 0xb0 && requiresZero kind then some .success else
        CPolicyFrame.framed (scanPolicyFormat kind).toNat kind args := by
  rw [requiresZero_eq, scanPolicyFormat_eq kind ordinary, CPolicyFrame.instruction_eq _ _ _ family]

end RegScript.CSource
