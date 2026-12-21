import RegScript.CSourceTree

/-! Read the typedefs used by the verifier. Clang's name filter
also returns unrelated declarations. Resolve the tag by identity within
this dump before projecting the ordered fields or enumeration members. -/
namespace RegScript.CSource
open Lean (Json)

private def stringField (j : Json) (key : String) := j.getObjValAs? String key

private def named (decls : Array Json) (kind name : String) : Except String Json := do
  let defs := decls.filter fun d =>
    (stringField d "kind").toOption == some kind && (stringField d "name").toOption == some name
  let #[d] := defs | throw s!"expected one {kind} for {name}, found {defs.size}"
  return d

private def checkNode (j : Json) (kind : String) (keys : List String) : Except String Unit := do
  unless (← stringField j "kind") == kind do throw s!"unsupported node, expected {kind}"
  for (key, _) in (← j.getObj?).toList do
    unless ["kind", "id", "loc", "range", "isReferenced", "isUsed"].contains key ||
        keys.contains key do throw s!"unsupported Clang field {kind}.{key}"

private def onlyChild (j : Json) : Except String Json := do
  let #[child] ← (← j.getObjVal? "inner").getArr? | throw "unsupported child count"
  return child

private def members (decls : Array Json) (name : String) (record : Bool) :
    Except String (List Json) := do
  let kind := if record then "Record" else "Enum"
  let spelling := (if record then "struct " else "enum ") ++ name
  let alias ← named decls "TypedefDecl" name
  checkNode alias "TypedefDecl" ["name", "type", "inner"]
  let tag ← onlyChild alias
  checkNode tag "ElaboratedType" ["type", "ownedTagDecl", "inner"]
  let ty ← onlyChild tag
  checkNode ty (kind ++ "Type") ["type", "decl"]
  let owned ← tag.getObjVal? "ownedTagDecl"
  checkNode owned (kind ++ "Decl") ["name"]
  let target ← ty.getObjVal? "decl"
  checkNode target (kind ++ "Decl") ["name"]
  let namedTag := record && (← stringField owned "name") == name
  unless (← stringField (← alias.getObjVal? "type") "qualType") == spelling &&
      (← clangType (← tag.getObjVal? "type")) == spelling &&
      (← clangType (← ty.getObjVal? "type")) == (if namedTag then spelling else name) do
    throw s!"unsupported typedef {name}"
  let id ← stringField target "id"
  let #[d] := decls.filter (fun d => (stringField d "id").toOption == some id)
    | throw s!"expected a unique tag for {name}"
  if namedTag then
    -- A named workspace has a forward declaration at the typedef.
    -- Require the definition Clang selected to complete that exact tag.
    let first ← stringField owned "id"
    let #[forward] := decls.filter (fun d => (stringField d "id").toOption == some first)
      | throw s!"expected a unique forward declaration for {name}"
    checkNode forward "RecordDecl" ["name", "tagUsed"]
    checkNode d "RecordDecl" ["name", "previousDecl", "tagUsed", "completeDefinition", "inner"]
    unless (← stringField target "name") == name && (← stringField d "name") == name &&
        (← stringField forward "name") == name && (← stringField forward "tagUsed") == "struct" &&
        (← stringField d "previousDecl") == first do
      throw s!"unsupported record chain for {name}"
  else
    unless (← stringField owned "name") == "" && target == owned do
      throw s!"unsupported anonymous typedef {name}"
  if record then
    unless namedTag do checkNode d "RecordDecl" ["tagUsed", "completeDefinition", "inner"]
    unless (← stringField d "tagUsed") == "struct" && (← d.getObjValAs? Bool "completeDefinition") do
      throw s!"unsupported record {name}"
  else
    checkNode d "EnumDecl" ["inner"]
  return (← (← d.getObjVal? "inner").getArr?).toList

private def structFields (decls : Array Json) (name : String) :
    Except String (List (String × String)) := do
  (← members decls name true).mapM fun f => do
    -- Bit fields and attributes would require their own interpretation.
    checkNode f "FieldDecl" ["name", "type"]
    return (← stringField f "name", ← clangType (← f.getObjVal? "type"))

private def implicitEnum (decls : Array Json) (name : String) : Except String (List String) := do
  (← members decls name false).mapM fun c => do
    checkNode c "EnumConstantDecl" ["name", "type"]
    unless (← clangType (← c.getObjVal? "type")) == "int" do throw "unsupported enum type"
    stringField c "name"

private def declaration {α : Type} [Lean.ToExpr α] (unit name : String)
    (read : Array Json → String → Except String α) : Lean.Elab.Term.TermElabM Lean.Expr := do
  let decls ← clangDeclarations name (← Lean.getFileName) unit #["-D_FORTIFY_SOURCE=0"]
  match read decls name with
  | .ok value => return Lean.toExpr value
  | .error msg => throwError "Clang failed to import {name}: {msg}"

elab "cStruct!" unit:str name:str : term => declaration unit.getString name.getString structFields

elab "cImplicitEnum!" unit:str name:str : term => declaration unit.getString name.getString implicitEnum

private def enumLiteral (decls : Array Json) (name : String) : Except String Nat := do
  let c ← named decls "EnumConstantDecl" name
  checkNode c "EnumConstantDecl" ["name", "type", "inner"]
  let expr ← onlyChild c
  checkNode expr "ConstantExpr" ["type", "valueCategory", "value", "inner"]
  let lit ← onlyChild expr
  checkNode lit "IntegerLiteral" ["type", "valueCategory", "value"]
  for j in [c, expr, lit] do
    unless (← clangType (← j.getObjVal? "type")) == "int" do throw "unsupported enum type"
  let val ← stringField lit "value"
  unless (← stringField expr "value") == val do throw "unsupported enum conversion"
  let some n := val.toNat? | throw "unsupported enum literal"
  return n

/-- Require a single nonnegative int literal, even when Clang could
constant-fold a more complicated initializer to the same number. -/
def clangEnum (name file : String) (unit : String := "verify.c")
    (flags : Array String := #[]) : IO Nat := do
  match enumLiteral (← clangDeclarations name file unit flags) name with
  | .ok value => return value
  | .error msg => throw <| IO.userError s!"Clang failed to import {name}: {msg}"

elab "cEnumValue!" name:str : term => do
  return Lean.mkNatLit (← clangEnum name.getString (← Lean.getFileName))

end RegScript.CSource
