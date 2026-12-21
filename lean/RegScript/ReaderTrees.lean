import RegScript.CSourceTree
import RegScript.ReaderPrograms

/-! Structural interpretation of the reader language in Clang's typed
syntax. This is independent of the source printer, including the choice
of operator, binding, parentheses, casts and the order of effects. -/
namespace RegScript.RestrictedC

open CSource (Tree)

private def literal (n : Nat) : Tree := .node s!"IntegerLiteral {n}:int" []

private def value (decl ty : String) : Tree :=
  .node ("ImplicitCastExpr LValueToRValue:" ++ ty) [.node ("DeclRefExpr " ++ decl ++ ":" ++ ty) []]

private def cast (ty : String) (arg : Tree) : Tree :=
  .node ("ImplicitCastExpr IntegralCast:" ++ ty) [arg]

private def decl (name : String) (init : Tree) : Tree :=
  .node "DeclStmt" [.node ("VarDecl " ++ name) [init]]

-- The readers use int literals, promoted bytes and unsigned words.
-- Shifts preserve the promoted left operand's type.
private structure Operand where
  ty : String
  tree : Tree

private def Operand.toType (a : Operand) (ty : String) :=
  if a.ty == ty then a.tree else cast ty a.tree

private def common (l r : Operand) :=
  if l.ty == "int" then r.ty else l.ty

private def Scalar.tree (env : α → Operand) : Scalar α → Operand
  | .lit n => ⟨"int", literal n⟩
  | .var v => env v
  | .to32 e => ⟨"uint32_t", .node "CStyleCastExpr IntegralCast:uint32_t" [(e.tree env).tree]⟩
  | .bin op a b =>
    let l := a.tree env
    let r := b.tree env
    let (symbol, shift) := match op with
      | .sub => ("-", false)
      | .mul => ("*", false)
      | .div => ("/", false)
      | .band => ("&", false)
      | .shl => ("<<", true)
      | .shr => (">>", true)
    let ty := if shift then l.ty else common l r
    ⟨ty, .node s!"BinaryOperator {symbol}:{ty}" [l.toType ty, if shift then r.tree else r.toType ty]⟩

private def Test.tree (env : α → Operand) : Test α → Tree
  | .both l r => .node "BinaryOperator &&:int" [l.tree env, r.tree env]
  | .cmp op a b =>
    let l := a.tree env
    let r := b.tree env
    let ty := common l r
    let symbol := match op with
      | .lt => "<"
      | .gt => ">"
      | .eq => "=="
      | .ne => "!="
    .node s!"BinaryOperator {symbol}:int" [l.toType ty, r.toType ty]

private def Load.tree (load : Load) : Tree :=
  let ptr := value "VarDecl p" "const uint8_t *"
  match load with
  | .byte => cast "uint32_t" (.node "ImplicitCastExpr LValueToRValue:uint8_t" [
      .node "UnaryOperator *:const uint8_t" [ptr]])
  | .le16 => .node "CallExpr:uint32_t" [
      .node "ImplicitCastExpr FunctionToPointerDecay:uint32_t (*)(const uint8_t *)" [
        .node "DeclRefExpr FunctionDecl le16:uint32_t (const uint8_t *)" []], ptr]

def SlotProgram.tree (p : SlotProgram) : Tree :=
  let arg : PageArg → Operand := fun
    | .page => ⟨"unsigned int", value "ParmVarDecl page" "unsigned int"⟩
    | .slots => ⟨"int", .node "DeclRefExpr EnumConstantDecl SLOTS:int" []⟩
  let bit : Operand := ⟨"unsigned int", value "VarDecl bit" "unsigned int"⟩
  let field : Field → Operand := fun
    | .bit => bit
    | .word => ⟨"unsigned int", value "VarDecl word" "unsigned int"⟩
  let tape : Tree := .node "ImplicitCastExpr LValueToRValue:const uint8_t *" [
    .node "MemberExpr ->tape:const uint8_t *const" [value "ParmVarDecl out" "const Output *"]]
  .node "FunctionDecl static page_slot:unsigned int (const Output *, unsigned int)" [
    .node "ParmVarDecl out:const Output *" [], .node "ParmVarDecl page:unsigned int" [],
    .node "CompoundStmt" [
      .node "IfStmt" [p.direct.tree arg, .node "ReturnStmt" [(p.early.tree arg).tree]],
      decl "bit:unsigned int" (p.bit.tree arg).tree,
      decl "p:const uint8_t *" (.node "BinaryOperator +:const uint8_t *" [
        tape, (p.offset.tree fun _ => bit).tree]),
      decl "word:unsigned int" (.node "ConditionalOperator:uint32_t" [
        p.condition.tree (fun _ => bit), p.yes.tree, p.no.tree]),
      .node "ReturnStmt" [(p.result.tree field).tree]]]

private def digit : Digit → Operand
  | .byte => ⟨"int", cast "int" (value "VarDecl byte" "uint8_t")⟩
  | .shift => ⟨"unsigned int", value "VarDecl shift" "unsigned int"⟩

private def ret (ok : Bool) : Tree :=
  .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [literal ok.toNat]]

private def Body.trees : Body → List Tree
  | .rejectIf t next => .node "IfStmt" [t.tree digit, ret false] :: next.trees
  | .insert e next =>
    .node "CompoundAssignOperator |=:uint32_t" [
      .node "DeclRefExpr VarDecl value:uint32_t" [], (e.tree digit).tree] :: next.trees
  | .whenTrue t body => [.node "IfStmt" [t.tree digit, .node "CompoundStmt" body.trees]]
  | .accept => [.node "BinaryOperator =:uint32_t" [
      .node "UnaryOperator *:uint32_t" [value "ParmVarDecl out" "uint32_t *"],
      value "VarDecl value" "uint32_t"], ret true]

private def readByte : Tree :=
  .node "CallExpr:_Bool" [
    .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, uint8_t *)" [
      .node "DeclRefExpr FunctionDecl rs_byte:_Bool (Reader *, uint8_t *)" []],
    value "ParmVarDecl r" "Reader *",
    .node "UnaryOperator &:uint8_t *" [.node "DeclRefExpr VarDecl byte:uint8_t" []]]

def ReaderProgram.tree (p : ReaderProgram) : Tree :=
  let loop : Tree := .node "ForStmt" [
    decl "shift:unsigned int" (cast "unsigned int" (literal p.first)),
    .node "Empty" [],
    .node "BinaryOperator <=:int" [(digit .shift).tree, cast "unsigned int" (literal p.last)],
    .node "CompoundAssignOperator +=:unsigned int" [
      .node "DeclRefExpr VarDecl shift:unsigned int" [], cast "unsigned int" (literal p.step)],
    .node "CompoundStmt" ([
      .node "DeclStmt" [.node "VarDecl byte:uint8_t" []],
      .node "IfStmt" [.node "UnaryOperator !:int" [readByte], ret false]] ++ p.body.trees)]
  .node "FunctionDecl rs_uleb32:_Bool (Reader *, uint32_t *)" [
    .node "ParmVarDecl r:Reader *" [], .node "ParmVarDecl out:uint32_t *" [],
    .node "CompoundStmt" [decl "value:uint32_t" (cast "uint32_t" (literal p.initial)), loop, ret false]]

end RegScript.RestrictedC
