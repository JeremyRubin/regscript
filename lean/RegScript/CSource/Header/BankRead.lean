import RegScript.CSource.Header.Calls

namespace RegScript.CSource.HeaderBankRead
open RestrictedC.Verifier.Walk (importedScanDequeOp)

set_option maxRecDepth 8192

structure Rules where
  explicitId : Nat
  shift : Nat
  indexed : Nat
  first : Nat
  second : Nat
  escape : Nat

private def kind : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:unsigned int" [.node "DeclRefExpr ParmVarDecl kind:unsigned int" []] =>
    true
  | _ => false

private def number : Tree → Option Nat
  | .node "IntegerLiteral 4:int" [] => some 4
  | .node "IntegerLiteral 160:int" [] => some 160
  | .node "IntegerLiteral 166:int" [] => some 166
  | .node "IntegerLiteral 254:int" [] => some 254
  | .node "IntegerLiteral 255:int" [] => some 255
  | _ => none

private def explicitId : Tree → Option Nat
  | .node "BinaryOperator &&:int" [
      .node "BinaryOperator >=:int" [k,.node "ImplicitCastExpr IntegralCast:unsigned int" [n]],
      .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
        .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, size_t, RsSpan *)"
          [.node "DeclRefExpr FunctionDecl rs_take:_Bool (Reader *, size_t, RsSpan *)" []],
        r,.node "ImplicitCastExpr IntegralCast:size_t" [.node "IntegerLiteral 1:int" []],
        .node "ImplicitCastExpr NullToPointer:RsSpan *" [.node "CStyleCastExpr NullToPointer:void *"
          [.node "IntegerLiteral 0:int" []]]]]] => do
    guard (kind k && DirectoryLoop.reader r)
    number n
  | _ => none

private def exception : Tree → Option Nat
  | .node "BinaryOperator !=:int" [k,.node "ImplicitCastExpr IntegralCast:unsigned int" [n]] => do
    guard (kind k)
    number n
  | _ => none

private def simple : Tree → Option (Nat × Nat × Nat × Nat)
  | .node "BinaryOperator &&:int" [.node "BinaryOperator &&:int" [
      .node "BinaryOperator !=:int" [.node "BinaryOperator >>:unsigned int" [k,s],
        .node "ImplicitCastExpr IntegralCast:unsigned int" [n]],a],b] => do
    let shift ← number s
    guard (kind k && shift < 32)
    return (shift,← number n,← exception a,← exception b)
  | _ => none

private def escape : Tree → Option Nat
  | .node "BinaryOperator &&:int" [.node "ImplicitCastExpr IntegralCast:int" [read],
      .node "BinaryOperator ||:int" [
        .node "BinaryOperator !=:int" [.node "ImplicitCastExpr IntegralCast:int" [age],n],
        .node "ImplicitCastExpr IntegralCast:int" [uleb]]] => do
    guard (HeaderOperand.readCall DirectoryLoop.reader "rs_byte" "uint8_t" "age" read &&
      HeaderOperand.byte "age" age &&
      HeaderOperand.readCall DirectoryLoop.reader "rs_uleb32" "uint32_t" "distance" uleb)
    number n
  | _ => none

def decode : Tree → Option Rules
  | .node "FunctionDecl static scan_deque_op:_Bool (Reader *, unsigned int)" [
      .node "ParmVarDecl r:Reader *" [],.node "ParmVarDecl kind:unsigned int" [],.node "CompoundStmt" [
        check,.node "IfStmt" [plain,.node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
          [.node "IntegerLiteral 1:int" []]]],
        .node "DeclStmt" [.node "VarDecl age:uint8_t" []],
        .node "DeclStmt" [.node "VarDecl distance:uint32_t" []],
        .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [result]]]] => do
    let threshold ← explicitId (← DirectoryLoop.reject check)
    let (shift,indexed,a,b) ← simple plain
    return ⟨threshold,shift,indexed,a,b,← escape result⟩
  | _ => none

theorem decoded : (decode importedScanDequeOp).isSome = true := by rfl
def rules := (decode importedScanDequeOp).get decoded

theorem round_trip :
    decode (RestrictedC.Verifier.Walk.scanDequeOp.tree false) = some rules := by
  rw [← RestrictedC.Verifier.Walk.scan_deque_op_source]
  exact (Option.some_get decoded).symm

/-- The explicit ID threshold and the two individual age exceptions
are separate tests in C. The first exception coincides with the threshold. -/
theorem fields : rules = ⟨160,4,4,160,166,255⟩ := by rfl

end RegScript.CSource.HeaderBankRead
