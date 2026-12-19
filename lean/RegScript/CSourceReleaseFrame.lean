import RegScript.CSource.Header.Predicates
import RegScript.CSourceFrontend
import RegScript.CPolicyFrame
import RegScript.ReleaseControl

namespace RegScript.CSource.ReleaseFrame
open Wire

open RestrictedC.Verifier

private def labelNames : Stmt → List String
  | .label (.enumVal name) nested => name :: labelNames nested
  | _ => []

private def attach (labels : List (String × Nat)) (first : Stmt) : Stmt :=
  labels.foldr (fun label body => .label (.enumVal label.1) body) first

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
private def selector : Expr := .load (.param "kind" u)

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

private inductive Format where
  | fixed (arity : UInt8) | curve | literal | site | marker

private def Format.code : Format → UInt8
  | .fixed n => n | .literal => 4 | .curve => 6 | .site => 7 | .marker => 8

private def r : Expr := .load (.param "r" "Reader *")
private def n : Expr := .var "n" w64
private def width : Expr := .var "width" w8
private def siteSelector : Expr := .var "selector" w8
private def arity : Expr := .var "arity" u
private def promote (x : Expr) := Expr.convert .integral i x
private def address (x : Expr) := Expr.unary "&" (x.ty ++ " *") x
private def invoke (name : String) (args : List Expr) : Expr :=
  let signature := String.intercalate ", " (args.map Expr.ty)
  .call b (.convert .function ("_Bool (*)(" ++ signature ++ ")")
    (.fn name ("_Bool (" ++ signature ++ ")"))) args
private def byte (x : Expr) := invoke "rs_byte" [r,address x]
private def compact := invoke "rs_compact" [r,address n]
private def take (len : Expr) := promote (invoke "rs_take"
    [r,.convert .integral sz len,.convert .nullPtr "RsSpan *" .null])
private def outcome (e : Expr) := Stmt.ret (.convert .integral "Outcome" e)
private def complete (ok : Expr) (failure := "INVALID") :=
  outcome (.cond i ok (.enumVal "COMPLETE") (.enumVal failure))
private def failUnless (e : Expr) :=
  Stmt.branch (.unary "!" i e) (outcome (.enumVal "INVALID")) .absent

private def Format.body : Format → List Stmt
  | .fixed a => [.eval (.op "=" u arity (.convert .integral u (.num a.toNat))), .stop]
  | .literal => [complete (.op "&&" i (promote compact)
      (promote (invoke "skip_literal" [r,.load n])))]
  | .site => [complete (.op "&&" i (promote (byte siteSelector)) (.group (.op "||" i
      (.op "!=" i (promote (.load siteSelector)) (.enumVal "SIGSITE_SAVE")) (take (.num 1)))))]
  | .curve => [
      failUnless (byte width),
      .branch (.load width)
        (complete (take (.op "*" u (.num 6 u) (.convert .integral u (.load width))))) .absent,
      failUnless compact,
      complete (.op "<=" i (.load n) (.convert .integral w64 (.num 1))) "SUCCESS_MARKER"]
  | .marker => [outcome (.enumVal "SUCCESS_MARKER")]

private structure Group where
  labels : List (String × Nat)
  format : Format

private def Group.code (g : Group) : List Stmt :=
  match g.format.body with
  | [] => []
  | first :: rest => attach g.labels first :: rest

private def fixedArity : Stmt → Option Nat
  | .label _ nested => fixedArity nested
  | .eval (.op "=" _ (.var "arity" _) (.convert .integral _ (.num count _))) => some count
  | _ => none

elab "scanLabels!" : term => do
  let .block [_,_,_,.switch _ (.block body),_] := Walk.scanPolicy.body
    | throwError "expected policy scan switch"
  let file ← Lean.getFileName
  let groups ← (body.filter fun s => !(labelNames s).isEmpty).mapM fun s => do
    return (← resolve file (labelNames s), fixedArity s)
  return Lean.toExpr groups

private def scanCases : List Group :=
  let groups : List (List (String × Nat) × Option Nat) := scanLabels!
  let formats := [Format.curve, .literal, .site] ++ List.replicate 4 Format.marker
  groups.zipWith (fun (labels, arity) special =>
    ⟨labels, (arity.map fun a => Format.fixed a.toUInt8).getD special⟩) formats

set_option maxRecDepth 8192 in
/-- Check the full IR shape as well as labels and arities. In particular
a missing break must not accidentally take the next group's arity. -/
theorem scan_switch : Walk.scanPolicy.body = .block [
    .declare [.named "n" w64], .declare [.named "width" w8, .named "selector" w8],
    .declare [.named "arity" u],
    .switch selector (.block (scanCases.flatMap Group.code ++ Format.marker.body.map Stmt.fallback)),
    complete (take (.load arity))] := rfl

def ifKind : Nat := cEnumValue! "P_IF"

/-- Actual return of the ordinary scan_policy switch. IF is dispatched by
the enclosing walker before this switch. -/
def scanPolicyFormat (kind : UInt8) : UInt8 :=
  ((scanCases.find? fun g => g.labels.any (·.2 == kind.toNat)).map Group.format).getD .marker |>.code

def shape (kind : UInt8) : UInt8 := if kind.toNat = ifKind then 5 else scanPolicyFormat kind

private def expected (kind : UInt8) : UInt8 :=
  if 0x2a ≤ kind.toNat && kind.toNat ≤ 0x2e then
    if kind.toNat ≤ 0x2b then 0 else if kind.toNat = 0x2c then 1 else 2
  else CPolicyFrame.format kind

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
