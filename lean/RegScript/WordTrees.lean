import RegScript.CSourceTree
import RegScript.WordPrograms

/-! Independently check the pointer arithmetic and integer promotions
in the generated loads and the operand order in the unsigned selector. -/
namespace RegScript.RestrictedC

open CSource (Tree)

private def pieceTree (part : WordPart) (high : Bool) (i : Nat) : Tree :=
  let ptr : Tree := .node "ImplicitCastExpr LValueToRValue:const uint8_t *" [
    .node "DeclRefExpr ParmVarDecl p:const uint8_t *" []]
  let offset : Tree := .node s!"IntegerLiteral {i}:int" []
  match part with
  | .byte =>
    let cast := if high then "CStyleCastExpr" else "ImplicitCastExpr"
    .node (cast ++ " IntegralCast:uint32_t") [
      .node "ImplicitCastExpr LValueToRValue:uint8_t" [
        .node "ArraySubscriptExpr:const uint8_t" [ptr, offset]]]
  | .half =>
    let addr := if i == 0 then ptr else .node "BinaryOperator +:const uint8_t *" [ptr, offset]
    .node "CallExpr:uint32_t" [
      .node "ImplicitCastExpr FunctionToPointerDecay:uint32_t (*)(const uint8_t *)" [
        .node "DeclRefExpr FunctionDecl le16:uint32_t (const uint8_t *)" []], addr]

def JoinedWord.tree (p : JoinedWord part) (name : String) : Tree :=
  .node s!"FunctionDecl static {name}:uint32_t (const uint8_t *)" [
    .node "ParmVarDecl p:const uint8_t *" [],
    .node "CompoundStmt" [.node "ReturnStmt" [
      .node "BinaryOperator |:uint32_t" [
        pieceTree part false p.low,
        .node "BinaryOperator <<:uint32_t" [
          pieceTree part true p.high, .node s!"IntegerLiteral {part.bits}:int" []]]]]]

def UnsignedSelect.tree (p : UnsignedSelect) : Tree :=
  let arg := fun (v : WordArg) =>
    let name := match v with | .a => "a" | .b => "b"
    Tree.node "ImplicitCastExpr LValueToRValue:unsigned int" [
      .node s!"DeclRefExpr ParmVarDecl {name}:unsigned int" []]
  .node "FunctionDecl static smaller:unsigned int (unsigned int, unsigned int)" [
    .node "ParmVarDecl a:unsigned int" [], .node "ParmVarDecl b:unsigned int" [],
    .node "CompoundStmt" [.node "ReturnStmt" [
      .node "ConditionalOperator:unsigned int" [
        .node "BinaryOperator <:int" [arg p.left, arg p.right], arg p.yes, arg p.no]]]]

end RegScript.RestrictedC
