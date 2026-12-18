import RegScript.CSourceTree
import RegScript.CursorPrograms

/-! Each cursor statement has an ordered, typed Clang interpretation.
Preserve the conditional evaluation of the pointer advance on null spans
and the old position used by the postincrement in the byte read. -/
namespace RegScript.RestrictedC
open CSource (Tree)

private def read (ty : String) (lvalue : Tree) : Tree :=
  .node ("ImplicitCastExpr LValueToRValue:" ++ ty) [lvalue]

private def param (arg ty : String) : Tree :=
  read ty (.node s!"DeclRefExpr ParmVarDecl {arg}:{ty}" [])

private def bytes : Tree := .node "MemberExpr ->bytes:RsSpan" [param "r" "Reader *"]
private def pos : Tree := .node "MemberExpr ->pos:size_t" [param "r" "Reader *"]
private def len : Tree := read "size_t" (.node "MemberExpr .len:size_t" [bytes])
private def data : Tree := read "const uint8_t *" (.node "MemberExpr .data:const uint8_t *" [bytes])
private def n := param "n" "size_t"
private def pointer : Tree := .node "MemberExpr ->p:const uint8_t *" [param "in" "Input *"]
private def count : Tree := .node "MemberExpr ->n:size_t" [param "in" "Input *"]
private def nullPointer : Tree := .node "ImplicitCastExpr NullToPointer:const uint8_t *" [
  .node "CStyleCastExpr NullToPointer:void *" [.node "IntegerLiteral 0:int" []]]

private def ret (success : Bool) : Tree := .node "ReturnStmt" [
  .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node s!"IntegerLiteral {success.toNat}:int" []]]

private def CursorOp.tree : CursorOp k → Tree
  | .checkSpan => .node "IfStmt" [
      .node "BinaryOperator >:int" [n, .node "BinaryOperator -:size_t" [len, read "size_t" pos]],
      ret false]
  | .borrow =>
    let out := param "out" "RsSpan *"
    let start : Tree := .node "ConditionalOperator:const uint8_t *" [
      data, .node "BinaryOperator +:const uint8_t *" [data, read "size_t" pos], nullPointer]
    let span : Tree := .node "CompoundLiteralExpr:RsSpan" [.node "InitListExpr:RsSpan" [start, n]]
    .node "IfStmt" [out, .node "BinaryOperator =:RsSpan" [
      .node "UnaryOperator *:RsSpan" [out], read "RsSpan" span]]
  | .skip => .node "CompoundAssignOperator +=:size_t" [pos, n]
  | .checkByte => .node "IfStmt" [
      .node "BinaryOperator ==:int" [read "size_t" pos, len], ret false]
  | .loadAndIncrement => .node "BinaryOperator =:uint8_t" [
      .node "UnaryOperator *:uint8_t" [param "out" "uint8_t *"],
      read "uint8_t" (.node "ArraySubscriptExpr:const uint8_t" [
        data, .node "UnaryOperator postfix ++:size_t" [pos]])]
  | .checkCount => .node "IfStmt" [
      .node "BinaryOperator >:int" [n, read "size_t" count], .node "ReturnStmt" [nullPointer]]
  | .save => .node "DeclStmt" [
      .node "VarDecl p:const uint8_t *" [read "const uint8_t *" pointer]]
  | .advance => .node "CompoundAssignOperator +=:const uint8_t *" [pointer, n]
  | .consume => .node "CompoundAssignOperator -=:size_t" [count, n]

def cursorTree (ops : List (CursorOp k)) : Tree :=
  let r : Tree := .node "ParmVarDecl r:Reader *" []
  let size : Tree := .node "ParmVarDecl n:size_t" []
  let body := fun last => Tree.node "CompoundStmt" (ops.map CursorOp.tree ++ [last])
  match k with
  | .span => .node "FunctionDecl rs_take:_Bool (Reader *, size_t, RsSpan *)" [
      r, size, .node "ParmVarDecl out:RsSpan *" [], body (ret true)]
  | .byte => .node "FunctionDecl rs_byte:_Bool (Reader *, uint8_t *)" [
      r, .node "ParmVarDecl out:uint8_t *" [], body (ret true)]
  | .input => .node "FunctionDecl static take:const uint8_t *(Input *, size_t)" [
      .node "ParmVarDecl in:Input *" [], size, body (.node "ReturnStmt" [
        read "const uint8_t *" (.node "DeclRefExpr VarDecl p:const uint8_t *" [])])]

end RegScript.RestrictedC
