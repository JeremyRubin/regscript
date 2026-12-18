import RegScript.CompactProgram
import RegScript.CSourceTree

namespace RegScript.RestrictedC
open CSource (Tree)

/-- The spellings of UINT64_C and the promotion in the rs_take call
depend on the two unsigned type aliases used by the target headers. -/
inductive CompactABI where | ul | ull | ilp32

private def literal (n : Nat) (ty := "int") : Tree := .node s!"IntegerLiteral {n}:{ty}" []

private def cast (ty : String) (a : Tree) : Tree := .node ("ImplicitCastExpr IntegralCast:" ++ ty) [a]

private def read (ty : String) (a : Tree) : Tree := .node ("ImplicitCastExpr LValueToRValue:" ++ ty) [a]

private def arg (name ty : String) := read ty (.node s!"DeclRefExpr ParmVarDecl {name}:{ty}" [])
private def localValue (name ty : String) := read ty (.node s!"DeclRefExpr VarDecl {name}:{ty}" [])
private def widthRef := localValue "width" "unsigned int"
private def reader := arg "r" "Reader *"

private def CompactLimit.tree (ty : String) : CompactLimit → Tree
  | .literal32 n => cast ty (literal n "unsigned int")
  | .literal64 n => literal n ty
  | .power bits => .node ("BinaryOperator <<:" ++ ty) [literal 1 ty, literal bits]
  | .forWidth n yes no => .node ("ConditionalOperator:" ++ ty) [
      .node "BinaryOperator ==:int" [widthRef, cast "unsigned int" (literal n)],
      yes.tree ty, no.tree ty]

private def ret (test : Tree) : Tree :=
  .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [test]]

private def store (value : Tree) : Tree :=
  .node "BinaryOperator =:uint64_t" [
    .node "UnaryOperator *:uint64_t" [arg "out" "uint64_t *"], value]

private def requireCall (fn args : String) (actual : List Tree) : Tree :=
  let decay := Tree.node s!"ImplicitCastExpr FunctionToPointerDecay:_Bool (*)({args})" [
    .node s!"DeclRefExpr FunctionDecl {fn}:_Bool ({args})" []]
  .node "IfStmt" [.node "UnaryOperator !:int" [.node "CallExpr:_Bool" (decay :: actual)],
    ret (literal 0)]

private def loop (stride : Nat) : Tree :=
  let i := localValue "i" "unsigned int"
  let byte : Tree := .node "ArraySubscriptExpr:const uint8_t" [
    read "const uint8_t *" (.node "MemberExpr .data:const uint8_t *" [
      .node "DeclRefExpr VarDecl payload:RsSpan" []]), i]
  .node "ForStmt" [
    .node "DeclStmt" [.node "VarDecl i:unsigned int" [cast "unsigned int" (literal 0)]],
    .node "Empty" [], .node "BinaryOperator <:int" [i, widthRef],
    .node "UnaryOperator ++:unsigned int" [.node "DeclRefExpr VarDecl i:unsigned int" []],
    .node "CompoundAssignOperator |=:uint64_t" [
      .node "DeclRefExpr VarDecl value:uint64_t" [],
      .node "BinaryOperator <<:uint64_t" [
        .node "CStyleCastExpr IntegralCast:uint64_t" [read "uint8_t" byte],
        .node "BinaryOperator *:unsigned int" [cast "unsigned int" (literal stride), i]]]]

def CompactProgram.tree (p : CompactProgram) (abi : CompactABI) : Tree :=
  let ty := match abi with | .ul => "unsigned long" | _ => "unsigned long long"
  let n := match abi with | .ilp32 => widthRef | _ => cast "size_t" widthRef
  let marker := localValue "marker" "uint8_t"
  let value := localValue "value" "uint64_t"
  .node "FunctionDecl rs_compact:_Bool (Reader *, uint64_t *)" [
    .node "ParmVarDecl r:Reader *" [], .node "ParmVarDecl out:uint64_t *" [],
    .node "CompoundStmt" [
      .node "DeclStmt" [.node "VarDecl marker:uint8_t" []],
      requireCall "rs_byte" "Reader *, uint8_t *" [
        reader, .node "UnaryOperator &:uint8_t *" [.node "DeclRefExpr VarDecl marker:uint8_t" []]],
      .node "IfStmt" [.node "BinaryOperator <:int" [cast "int" marker, literal p.marker],
        .node "CompoundStmt" [store (cast "uint64_t" marker), ret (literal 1)]],
      .node "DeclStmt" [.node "VarDecl width:unsigned int" [.node "BinaryOperator <<:unsigned int" [
        literal p.widthBase "unsigned int", .node "BinaryOperator -:int" [cast "int" marker, literal p.marker]]]],
      .node "DeclStmt" [.node "VarDecl payload:RsSpan" []],
      requireCall "rs_take" "Reader *, size_t, RsSpan *" [reader, n,
        .node "UnaryOperator &:RsSpan *" [.node "DeclRefExpr VarDecl payload:RsSpan" []]],
      .node "DeclStmt" [.node "VarDecl value:uint64_t" [cast "uint64_t" (literal p.initial)]],
      loop p.stride, store value,
      ret (.node "BinaryOperator >=:int" [value, p.minimum.tree ty])]]

private def LiteralTest.expr (sameType : Bool) : LiteralTest → Tree
  | .fits =>
    let len := read "size_t" (.node "MemberExpr .len:size_t" [.node "MemberExpr ->bytes:RsSpan" [reader]])
    let pos := read "size_t" (.node "MemberExpr ->pos:size_t" [reader])
    let left := Tree.node "BinaryOperator -:size_t" [len, pos]
    .node "BinaryOperator <=:int" [arg "len" "uint64_t", if sameType then left else cast "uint64_t" left]
  | .take =>
    let kind := if sameType then "NoOp" else "IntegralCast"
    cast "int" (.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, size_t, RsSpan *)" [
        .node "DeclRefExpr FunctionDecl rs_take:_Bool (Reader *, size_t, RsSpan *)" []],
      reader, .node s!"CStyleCastExpr {kind}:size_t" [arg "len" "uint64_t"],
      .node "ImplicitCastExpr NullToPointer:RsSpan *" [
        .node "CStyleCastExpr NullToPointer:void *" [literal 0]]])
  | .andThen a b => .node "BinaryOperator &&:int" [a.expr sameType, b.expr sameType]

def LiteralTest.tree (p : LiteralTest) (sameType : Bool) : Tree :=
  .node "FunctionDecl static skip_literal:_Bool (Reader *, uint64_t)" [
    .node "ParmVarDecl r:Reader *" [], .node "ParmVarDecl len:uint64_t" [],
    .node "CompoundStmt" [ret (p.expr sameType)]]

end RegScript.RestrictedC
