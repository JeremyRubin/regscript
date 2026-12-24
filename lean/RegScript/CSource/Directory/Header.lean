import RegScript.CSourceDequeHeader
import RegScript.CSource.Clang.Integer
import RegScript.CSource.Directory.Loop

namespace RegScript.CSource.DequeHeader

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Plan where
  mask : Nat
  initial : Nat
  flag : Nat
  maxCharge : Nat
  escape : Nat
  regionMask : Nat
  shift : Nat
  threshold : Nat
  exception : Nat

private def output (name : String) : Tree → Bool
  | .node tag [.node "ImplicitCastExpr LValueToRValue:RsDirectoryHeader *"
      [.node "DeclRefExpr ParmVarDecl out:RsDirectoryHeader *" []]] =>
    tag == "MemberExpr ->" ++ name
  | _ => false

private def byte (name : String) : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:uint8_t" [.node tag []] =>
    tag == "DeclRefExpr VarDecl " ++ name ++ ":uint8_t"
  | _ => false

private def readByte (name : String) : Tree → Bool
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, uint8_t *)"
        [.node "DeclRefExpr FunctionDecl rs_byte:_Bool (Reader *, uint8_t *)" []],r,
      .node "UnaryOperator &:uint8_t *" [.node tag []]]] =>
    DirectoryLoop.reader r && tag == "DeclRefExpr VarDecl " ++ name ++ ":uint8_t"
  | _ => false

private def masked : Tree → Option Nat
  | .node "BinaryOperator &:int" [.node "ImplicitCastExpr IntegralCast:int" [x],n] => do
    guard (byte "first" x)
    Tree.literal "int" n
  | _ => none

private def charge : Tree → Option Nat
  | .node "BinaryOperator &&:int" [flag,.node "BinaryOperator ||:int" [
      .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
        .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, uint32_t *)"
          [.node "DeclRefExpr FunctionDecl rs_uleb32:_Bool (Reader *, uint32_t *)" []],r,
        .node "UnaryOperator &:uint32_t *" [dest]]],
      .node "BinaryOperator >:int" [.node "ImplicitCastExpr LValueToRValue:uint32_t" [src],
        .node "ImplicitCastExpr IntegralCast:uint32_t"
          [.node "DeclRefExpr EnumConstantDecl RS_BLOCK_COMPUTE_LIMIT:int" []]]]] => do
    guard (DirectoryLoop.reader r && output "contribution:uint32_t" dest &&
      output "contribution:uint32_t" src)
    masked flag
  | _ => none

private def counts : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:unsigned int"
      [.node "DeclRefExpr VarDecl counts:unsigned int" []] => true
  | _ => false

private def compact : Tree → Option (Nat × Nat × Nat)
  | .node "IfStmt" [.node "BinaryOperator <:int" [x,.node "ImplicitCastExpr IntegralCast:unsigned int" [n]],
      .node "CompoundStmt" [
        .node "BinaryOperator =:unsigned int" [r,.node "BinaryOperator &:unsigned int"
          [y,.node "ImplicitCastExpr IntegralCast:unsigned int" [mask]]],
        .node "BinaryOperator =:unsigned int" [t,.node "BinaryOperator >>:unsigned int" [z,shift]],
        .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
          [.node "IntegerLiteral 1:int" []]]]] => do
    guard (counts x && counts y && counts z && output "regions:unsigned int" r &&
      output "routines:unsigned int" t)
    return (← Tree.literal "int" n, ← Tree.literal "int" mask, ← Tree.literal "int" shift)
  | _ => none

private def pairTest (op : String) : Tree → Tree → Option Nat
  | .node a [.node "ImplicitCastExpr LValueToRValue:unsigned int" [r],
      .node "ImplicitCastExpr IntegralCast:unsigned int" [x]],
    .node b [.node "ImplicitCastExpr IntegralCast:int" [t],y] => do
    guard (a == "BinaryOperator " ++ op ++ ":int" && a == b &&
      output "regions:unsigned int" r && byte "routines" t)
    let n ← Tree.literal "int" x
    guard (n == (← Tree.literal "int" y))
    return n
  | _,_ => none

/-- The same escape code must select the long form and bias its region
count. Both comparisons in each canonicality test use the same bound. -/
def decode : Tree → Option Plan
  | .node "FunctionDecl static inline rs_directory_header:_Bool (Reader *, RsDirectoryHeader *)" [
      .node "ParmVarDecl r:Reader *" [],.node "ParmVarDecl out:RsDirectoryHeader *" [],
      .node "CompoundStmt" [
        .node "DeclStmt" [.node "VarDecl first:uint8_t" [],.node "VarDecl routines:uint8_t" []],
        first,.node "BinaryOperator =:uint32_t" [dest,initial],check,
        .node "DeclStmt" [.node "VarDecl counts:unsigned int"
          [.node "ImplicitCastExpr IntegralCast:unsigned int" [mask]]],
        short,next,.node "BinaryOperator =:unsigned int" [r,.node "BinaryOperator -:unsigned int"
          [x,.node "ImplicitCastExpr IntegralCast:unsigned int" [bias]]],
        .node "BinaryOperator =:unsigned int" [t,.node "ImplicitCastExpr IntegralCast:unsigned int" [n]],
        .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
          [.node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [a,b],
            .node "BinaryOperator &&:int" [c,d]]]]]] => do
    guard (readByte "first" (← DirectoryLoop.reject first) && output "contribution:uint32_t" dest)
    let (escape, low, shift) ← compact short
    guard (readByte "routines" (← DirectoryLoop.reject next) && counts x &&
      output "regions:unsigned int" r && output "routines:unsigned int" t && byte "routines" n)
    guard (escape == (← Tree.literal "int" bias))
    return ⟨← masked mask, ← Tree.literal "unsigned int" initial,
      ← charge (← DirectoryLoop.reject check), limit, escape, low, shift,
      ← pairTest ">=" a b, ← pairTest "==" c d⟩
  | _ => none

theorem decoded : (decode source).isSome = true := by rfl

def plan := (decode source).get decoded

theorem plan_eq : plan = ⟨127,4294967295,128,4000000,63,7,3,8,7⟩ := by rfl

end RegScript.CSource.DequeHeader
