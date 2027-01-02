import Lean

/-! Import the restricted C functions after preprocessing and type checking.
Keep the order of children, including the empty condition-variable slot in
a for-loop. Clang inserts casts for C promotions and these must also match.
This importer has no dependency on the C printer. -/
namespace RegScript.CSource

inductive Tree where
  | node (tag : String) (args : List Tree)
  deriving Lean.ToExpr, Repr

open Lean (Json)

private def field (j : Json) (key : String) := j.getObjValAs? String key

private def children (j : Json) : Except String (Array Json) := do
  match j.getObjValD "inner" with
  | .null => return #[]
  | a => a.getArr?

-- Clang's JSON printer uses either spelling for the C11 boolean type.
-- Normalize boolean results and parameters without touching identifiers.
private def normalizeBool (name : String) : String :=
  -- Adjacent parameters share a comma. The first pass matches alternating
  -- booleans in each run, leaving only isolated matches for the second.
  let middle (s : String) := s.replace ", bool," ", _Bool,"
  let name := ((middle (middle name)).replace "(bool," "(_Bool,").replace ", bool)" ", _Bool)"
  let name := name.replace ", bool *" ", _Bool *"
  if name == "bool" || name.startsWith "bool " then "_Bool" ++ (name.drop 4).toString
  else name

#guard normalizeBool "size_t (RsSpan, const RsSpan *, size_t, bool, bool, uint8_t *)" ==
  "size_t (RsSpan, const RsSpan *, size_t, _Bool, _Bool, uint8_t *)"

def clangType (t : Json) : Except String String := do
  let name := normalizeBool (← field t "qualType")
  if let .ok base := field t "desugaredQualType" then
    unless normalizeBool base == name || [
        ("uint32_t", "unsigned int"), ("uint8_t", "unsigned char"),
        ("uint64_t", "unsigned long long"), ("uint64_t", "unsigned long"),
        ("uint16_t", "unsigned short"), ("int64_t", "long long"), ("int64_t", "long"),
        ("max_align_t", "long double"), ("RsWorkspace", "struct RsWorkspace"),
        ("RsPageReads", "struct RsPageReads"),
        ("int16_t", "short"), ("const int16_t", "const short"),
        ("const uint16_t", "const unsigned short"),
        ("const uint32_t", "const unsigned int"), ("const size_t", "const unsigned long"),
        ("const size_t", "const unsigned int"),
        ("Z16Page", "void (*)(void *, size_t, const uint8_t *, size_t)"),
        ("const uint8_t", "const unsigned char"), ("size_t", "unsigned long"),
        ("size_t", "unsigned int")].contains (name, base) do
      throw s!"unsupported C type {name} = {base}"
  return name

private def tag (j : Json) (kind ty : String) : Except String String := do
  match kind with
  | "FunctionDecl" | "VarDecl" | "ParmVarDecl" =>
    let storage := ((field j "storageClass").toOption.map (· ++ " ")).getD ""
    let inlineSpec := if j.getObjValD "inline" == .bool true then "inline " else ""
    return storage ++ inlineSpec ++ (← field j "name")
  | "DeclRefExpr" =>
    let decl ← j.getObjVal? "referencedDecl"
    return (← field decl "kind") ++ " " ++ (← field decl "name")
  | "MemberExpr" =>
    let arrow ← j.getObjValAs? Bool "isArrow"
    return (if arrow then "->" else ".") ++ (← field j "name")
  | "IntegerLiteral" => field j "value"
  | "ImplicitCastExpr" | "CStyleCastExpr" => field j "castKind"
  | "UnaryOperator" =>
    let fixity := if ← j.getObjValAs? Bool "isPostfix" then "postfix " else ""
    return fixity ++ (← field j "opcode")
  | "CompoundAssignOperator" =>
    let lhs ← clangType (← j.getObjVal? "computeLHSType")
    let result ← clangType (← j.getObjVal? "computeResultType")
    let op ← field j "opcode"
    return if lhs == ty && result == ty then op else s!"{op} [{lhs},{result}]"
  | "EnumDecl" => return (field j "name").toOption.getD ""
  | "EnumConstantDecl" => field j "name"
  | "ConstantExpr" => return (field j "value").toOption.getD ""
  | "UnaryExprOrTypeTraitExpr" =>
    let op ← field j "name"
    unless op == "sizeof" || op == "alignof" do throw s!"unsupported type operator {op}"
    if let .ok arg := j.getObjVal? "argType" then
      return op ++ "(" ++ (← clangType arg) ++ ")"
    return op
  | "SwitchStmt" | "CaseStmt" | "DefaultStmt" => return ""
  | "BinaryOperator" => field j "opcode"
  | "CompoundStmt" | "ReturnStmt" | "IfStmt" | "ForStmt" | "WhileStmt" | "DeclStmt"
  | "CompoundLiteralExpr" | "InitListExpr" | "ArraySubscriptExpr" | "AlwaysInlineAttr"
  | "CallExpr" | "ConditionalOperator" | "ImplicitValueInitExpr" | "DoStmt"
  | "ContinueStmt" | "BreakStmt" => return ""
  | _ => throw s!"unsupported Clang node {kind}"

private partial def importTree (j : Json) : Except String Tree := do
  let obj ← j.getObj?
  if obj.isEmpty then return .node "Empty" []
  let kind ← field j "kind"
  for (key, _) in obj.toList do
    unless ["nonOdrUseReason", "argType", "isReferenced", "kind", "id", "inner", "loc", "range", "type", "valueCategory", "name",
            "mangledName", "previousDecl", "isUsed", "storageClass", "init", "referencedDecl",
            "referencedMemberDecl", "isArrow", "value", "castKind", "isPostfix", "canOverflow",
            "inline", "hasElse", "isPartOfExplicitCast", "array_filler",
            "opcode", "computeLHSType", "computeResultType"].contains key do
      throw s!"unsupported Clang field {kind}.{key}"
  let args ← (← children j).toList.mapM importTree
  -- Clang places the default value and explicit elements of a partially
  -- filled array in a separate list. Dropping it would lose writes.
  let args ← match j.getObjValD "array_filler" with
    | .null => pure args
    | data => do
      unless kind == "InitListExpr" do throw "unexpected array filler"
      pure (args ++ [.node "ArrayFiller" (← (← data.getArr?).toList.mapM importTree)])
  if kind == "ParenExpr" then
    let [x] := args | throw "unsupported parentheses"
    return x
  let ty ← if obj.contains "type" then clangType (j.getObjValD "type") else pure ""
  let payload ← tag j kind ty
  let head := if payload.isEmpty then kind else kind ++ " " ++ payload
  return .node (if ty.isEmpty then head else head ++ ":" ++ ty) args

/-- Resolve the C translation unit relative to the Lean package of the
calling proof. Mutation tests have their own toolchain file and C tree. -/
def translationUnit (file unit : String) : IO System.FilePath := do
  let here := System.FilePath.mk file
  let here ← if ← here.pathExists then pure here
    else Lean.findLean (← Lean.getSrcSearchPath) `RegScript.CSourceTree
  let mut dir ← IO.FS.realPath here
  repeat
    let some parent := dir.parent | throw <| IO.userError s!"no Lean package for {here}"
    dir := parent
    if ← (dir / "lean-toolchain").pathExists then
      return dir / ".." / "interpreter" / unit

-- The filter can produce several consecutive JSON values, including
-- forward declarations and declarations with longer names.
open Std.Internal.Parsec in
def clangDeclarations (name file unit : String) (flags : Array String := #[]) : IO (Array Json) := do
  let source ← translationUnit file unit
  let clang := (← IO.getEnv "REGSCRIPT_CLANG").getD "/usr/bin/clang"
  let p ← IO.Process.output {
    cmd := clang
    env := #[("DYLD_LIBRARY_PATH", none), ("DYLD_FALLBACK_LIBRARY_PATH", none)]
    args := flags ++ #["-std=c11", "-fsyntax-only", "-Xclang", "-ast-dump=json",
      "-Xclang", "-ast-dump-filter", "-Xclang", name, source.toString]}
  unless p.exitCode == 0 do throw <| IO.userError s!"Clang failed to import {name}: {p.stderr}"
  match (String.ws *> many Lean.Json.Parser.anyCore <* eof).run p.stdout with
  | .ok decls => return decls
  | .error msg => throw <| IO.userError s!"Clang failed to import {name}: {msg}"

private def definition (name : String) (decls : Array Json) : Except String Tree := do
  let defs ← decls.filterM fun d => do
    unless (field d "kind").toOption == some "FunctionDecl" &&
        (field d "name").toOption == some name do return false
    return (← children d).any fun c => (field c "kind").toOption == some "CompoundStmt"
  let #[d] := defs | throw s!"expected one definition of {name}, found {defs.size}"
  importTree d

def clangTree (name file unit : String) (flags : Array String := #[]) : IO Tree := do
  match definition name (← clangDeclarations name file unit flags) with
  | .ok tree => return tree
  | .error msg => throw <| IO.userError s!"Clang failed to import {name}: {msg}"

elab "cTree!" unit:str name:str "[" flags:str,* "]" : term => do
  return Lean.toExpr (← clangTree name.getString (← Lean.getFileName) unit.getString
    (flags.getElems.map (·.getString)))

end RegScript.CSource
