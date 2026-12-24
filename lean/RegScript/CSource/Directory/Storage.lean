import RegScript.CSource.Clang.Integer
import RegScript.CSource.Directory.Loop

namespace RegScript.CSource.DequeControl

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

inductive Allocation where | zero | fresh

structure Storage where
  registers : Nat
  cursorWidth : Nat
  cursorFill : Nat
  owns : Bool → Bool → Bool
  allocate : Bool → Allocation
  onFailure : Tree

private def workspace : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:RsWorkspace *" [.node "MemberExpr ->w:RsWorkspace *" [m]] =>
    DirectoryLoop.machine m
  | _ => false

private def lengths : Tree → Bool
  | .node "ImplicitCastExpr ArrayToPointerDecay:uint16_t *" [.node "MemberExpr ->length:uint16_t[1015]" [w]] =>
    workspace w
  | _ => false

private def clear : Tree → Bool
  | .node "CallExpr:void *" [
      .node "ImplicitCastExpr FunctionToPointerDecay:void *(*)(void *, int, unsigned long)"
        [.node "DeclRefExpr FunctionDecl memset:void *(void *, int, unsigned long)" []],
      .node "ImplicitCastExpr BitCast:void *" [dest],.node "IntegerLiteral 0:int" [],
      .node "BinaryOperator *:unsigned long" [.node "ImplicitCastExpr IntegralCast:unsigned long"
        [.node "DeclRefExpr EnumConstantDecl RS_REGISTERS:int" []],
        .node "UnaryExprOrTypeTraitExpr sizeof:unsigned long"
          [.node "ArraySubscriptExpr:uint16_t" [base,.node "IntegerLiteral 0:int" []]]]] =>
    lengths dest && lengths base
  | _ => false

private def cursors : Tree → Option Nat
  | .node "BinaryOperator *:unsigned long" [.node ty [],
      .node "ImplicitCastExpr IntegralCast:unsigned long" [.node "ImplicitCastExpr LValueToRValue:unsigned int"
        [.node "MemberExpr .cursor_count:unsigned int" [.node "DeclRefExpr VarDecl d:Deques" []]]]] =>
    match ty with
    | "UnaryExprOrTypeTraitExpr sizeof(uint32_t):unsigned long" => some 4
    | "UnaryExprOrTypeTraitExpr sizeof(uint16_t):unsigned long" => some 2
    | "UnaryExprOrTypeTraitExpr sizeof(uint8_t):unsigned long" => some 1
    | _ => none
  | _ => none

private def cursorBytes : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:size_t" [.node "DeclRefExpr VarDecl cursor_bytes:size_t" []] => true
  | _ => false

private def total : Tree → Bool
  | .node "ImplicitCastExpr IntegralCast:size_t"
      [.node "ImplicitCastExpr LValueToRValue:unsigned int" [.node "MemberExpr .bank_bytes:unsigned int"
        [.node "DeclRefExpr VarDecl d:Deques" []]]] => true
  | _ => false

private def localWorkspace : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:RsWorkspace *" [.node "DeclRefExpr VarDecl w:RsWorkspace *" []] => true
  | _ => false

private def cellWidth : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:unsigned int" [.node "MemberExpr ->cell_width:unsigned int" [w]] =>
    localWorkspace w
  | _ => false

/-- The resident reserve and initial pointer must skip the same cells
whose lengths were cleared. Check the casts before each product. -/
private def resident : Tree → Tree → Bool
  | .node "BinaryOperator *:size_t" [.node "CStyleCastExpr IntegralCast:size_t" [
      .node "BinaryOperator -:unsigned int" [
        .node "ImplicitCastExpr LValueToRValue:unsigned int" [.node "MemberExpr ->resident_slots:unsigned int" [s]],
        .node "ImplicitCastExpr IntegralCast:unsigned int" [.node "DeclRefExpr EnumConstantDecl RS_REGISTERS:int" []]]],
      .node "ImplicitCastExpr IntegralCast:size_t" [a]],
    .node "BinaryOperator +:uint8_t *" [.node "ImplicitCastExpr ArrayToPointerDecay:uint8_t *"
      [.node "MemberExpr ->payload:uint8_t[]" [p]],.node "BinaryOperator *:unsigned int" [
        .node "ImplicitCastExpr IntegralCast:unsigned int" [.node "DeclRefExpr EnumConstantDecl RS_REGISTERS:int" []],b]] =>
    localWorkspace s && localWorkspace p && cellWidth a && cellWidth b
  | _, _ => false

private def arrays : Tree → Bool
  | .node "ImplicitCastExpr IntegralCast:int" [.node "ImplicitCastExpr LValueToRValue:_Bool"
      [.node "MemberExpr .has_arrays:_Bool" [.node "DeclRefExpr VarDecl d:Deques" []]]] => true
  | _ => false

private def size : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:size_t" [.node "DeclRefExpr VarDecl size:size_t" []] => true
  | _ => false

private def condition : Tree → Option (Bool → Bool → Bool)
  | .node op [a,.node "BinaryOperator >:int" [n,.node "ImplicitCastExpr LValueToRValue:size_t"
      [.node "DeclRefExpr VarDecl reserve:size_t" []]]] => do
    guard (arrays a && size n)
    match op with
    | "BinaryOperator ||:int" => return fun flag overflow => flag || overflow
    | "BinaryOperator &&:int" => return fun flag overflow => flag && overflow
    | _ => none
  | _ => none

private def allocator : Tree → Option Allocation
  | .node "CallExpr:void *" [
      .node "ImplicitCastExpr FunctionToPointerDecay:void *(*)(unsigned long, unsigned long)"
        [.node "DeclRefExpr FunctionDecl calloc:void *(unsigned long, unsigned long)" []],
      .node "ImplicitCastExpr IntegralCast:unsigned long" [.node "IntegerLiteral 1:int" []],n] => do
    guard (size n)
    return .zero
  | .node "CallExpr:void *" [
      .node "ImplicitCastExpr FunctionToPointerDecay:void *(*)(unsigned long)"
        [.node "DeclRefExpr FunctionDecl malloc:void *(unsigned long)" []],n] => do
    guard (size n)
    return .fresh
  | _ => none

private def owned : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:uint8_t *" [.node "DeclRefExpr VarDecl owned:uint8_t *" []] => true
  | _ => false

private def allocation : List Tree → Option ((Bool → Allocation) × Tree)
  | [.node "BinaryOperator =:uint8_t *" [.node "DeclRefExpr VarDecl owned:uint8_t *" [],
       .node "ImplicitCastExpr BitCast:uint8_t *" [.node "ConditionalOperator:void *" [a,yes,no]]],
     .node "IfStmt" [.node "UnaryOperator !:int" [ptr],.node "CompoundStmt" [
       store@(.node "BinaryOperator =:RsWorkspaceError" [.node "MemberExpr ->error:RsWorkspaceError" [w],
         .node "ImplicitCastExpr IntegralCast:RsWorkspaceError" [_]]),
       .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "IntegerLiteral 0:int" []]]]],
     .node "BinaryOperator =:uint8_t *" [.node "DeclRefExpr VarDecl storage:uint8_t *" [],src]] => do
    guard (arrays a && owned ptr && localWorkspace w && owned src)
    let onArray ← allocator yes
    let onPlain ← allocator no
    return (fun hasArrays => if hasArrays then onArray else onPlain,store)
  | _ => none

private def storage : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:uint8_t *" [.node "DeclRefExpr VarDecl storage:uint8_t *" []] => true
  | _ => false

/-- Clear the declared ages once, after installing the workspace pointer.
The guard and the byte count must both use the cursor byte length. -/
private def clearCursors : Tree → Option Nat
  | .node "IfStmt" [guardBytes,.node "CallExpr:void *" [
      .node "ImplicitCastExpr FunctionToPointerDecay:void *(*)(void *, int, unsigned long)"
        [.node "DeclRefExpr FunctionDecl memset:void *(void *, int, unsigned long)" []],
      .node "ImplicitCastExpr BitCast:void *" [.node "ImplicitCastExpr LValueToRValue:uint8_t *"
        [.node "MemberExpr .ages:uint8_t *" [.node "DeclRefExpr VarDecl d:Deques" []]]],
      byte,n]] => do
    guard (cursorBytes guardBytes && cursorBytes n)
    Tree.literal "int" byte
  | _ => none

private def install : Tree → Tree → Bool
  | .node "BinaryOperator =:uint8_t *" [.node "MemberExpr .ages:uint8_t *"
      [.node "DeclRefExpr VarDecl d:Deques" []],
      .node "CStyleCastExpr BitCast:uint8_t *" [.node "UnaryOperator &:uint16_t (*)[1000]"
        [.node "MemberExpr ->order:uint16_t[1000]" [w]]]],
    .node "BinaryOperator =:uint8_t *" [.node "MemberExpr .arena:uint8_t *"
      [.node "DeclRefExpr VarDecl d:Deques" []],y] => localWorkspace w && storage y
  | _, _ => false

def decodeStorage (registers : Nat) : List Tree → Option Storage
  | [reset,.node "DeclStmt" [.node "VarDecl cursor_bytes:size_t" [ages]],
     .node "DeclStmt" [.node "VarDecl size:size_t" [bytes]],
     .node "DeclStmt" [.node "VarDecl w:RsWorkspace *" [w]],
     .node "DeclStmt" [.node "VarDecl reserve:size_t" [capacity]],
     .node "DeclStmt" [.node "VarDecl owned:uint8_t *" [.node "ImplicitCastExpr NullToPointer:uint8_t *"
       [.node "CStyleCastExpr NullToPointer:void *" [.node "IntegerLiteral 0:int" []]]]],
     .node "DeclStmt" [.node "VarDecl storage:uint8_t *" [payload]],
     .node "IfStmt" [test,.node "CompoundStmt" body],start,fill,arena] => do
    guard (clear reset && total bytes && workspace w && resident capacity payload && install start arena)
    let (allocate,store) ← allocation body
    return ⟨registers,← cursors ages,← clearCursors fill,← condition test,allocate,store⟩
  | _ => none

end RegScript.CSource.DequeControl
