import RegScript.HeaderProgram
import RegScript.CSourceTree

namespace RegScript.RestrictedC

open CSource (Tree)

private def deref (decl ty : String) : Tree :=
  .node ("ImplicitCastExpr LValueToRValue:" ++ ty) [.node ("DeclRefExpr " ++ decl ++ ":" ++ ty) []]

private def member (name : String) (ty := "unsigned int") : Tree :=
  .node ("MemberExpr ->" ++ name ++ ":" ++ ty) [deref "ParmVarDecl h" "Header *"]

private def read (name : String) : Tree :=
  .node "ImplicitCastExpr LValueToRValue:unsigned int" [member name]

private def FieldCount.tree : FieldCount → Tree
  | .available => read "available"
  | .width => deref "ParmVarDecl width" "unsigned int"

private def integer (n : Nat) (ty := "unsigned int") : Tree :=
  .node ("ImplicitCastExpr IntegralCast:" ++ ty) [.node s!"IntegerLiteral {n}:int" []]

private def result (b : Bool) : Tree :=
  .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [
    .node s!"IntegerLiteral {b.toNat}:int" []]]

private def update (op name : String) (value : Tree) : Tree :=
  .node ("CompoundAssignOperator " ++ op ++ ":unsigned int") [member name, value]

private def refill (p : HeaderProgram) : Tree :=
  let next := deref "VarDecl next" "const uint8_t *"
  let take : Tree := .node "CallExpr:const uint8_t *" [
    .node "ImplicitCastExpr FunctionToPointerDecay:const uint8_t *(*)(Input *, size_t)" [
      .node "DeclRefExpr FunctionDecl take:const uint8_t *(Input *, size_t)" []],
    .node "UnaryOperator &:Input *" [member "in" "Input"], integer p.take "size_t"]
  let byte : Tree := .node "CStyleCastExpr IntegralCast:unsigned int" [
    .node "ImplicitCastExpr LValueToRValue:uint8_t" [.node "UnaryOperator *:const uint8_t" [next]]]
  .node "WhileStmt" [.node "BinaryOperator <:int" [p.buffered.tree, p.required.tree],
    .node "CompoundStmt" [
      .node "DeclStmt" [.node "VarDecl next:const uint8_t *" [take]],
      .node "IfStmt" [.node "UnaryOperator !:int" [next], result false],
      update "|=" "bits" (.node "BinaryOperator <<:unsigned int" [byte, p.appendAt.tree]),
      update "+=" "available" (integer p.increment)]]

def HeaderProgram.tree (p : HeaderProgram) : Tree :=
  let mask : Tree := .node "BinaryOperator -:unsigned int" [
    .node "BinaryOperator <<:unsigned int" [
      .node s!"IntegerLiteral {p.maskBit}:unsigned int" [], p.maskShift.tree],
    integer p.subtract]
  .node "FunctionDecl static read_field:_Bool (Header *, unsigned int, unsigned int *)" [
    .node "ParmVarDecl h:Header *" [], .node "ParmVarDecl width:unsigned int" [],
    .node "ParmVarDecl value:unsigned int *" [],
    .node "CompoundStmt" [refill p,
      .node "BinaryOperator =:unsigned int" [
        .node "UnaryOperator *:unsigned int" [deref "ParmVarDecl value" "unsigned int *"],
        .node "BinaryOperator &:unsigned int" [read "bits", mask]],
      update ">>=" "bits" p.discard.tree, update "-=" "available" p.consume.tree, result true]]

end RegScript.RestrictedC
