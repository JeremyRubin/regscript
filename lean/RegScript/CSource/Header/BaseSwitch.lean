import RegScript.CSource.Header.BaseRead

namespace RegScript.CSource.BaseScan
open HeaderOperand (byte)
open RestrictedC.Verifier.Walk (importedScanBase)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Switch where
  widths : List Nat
  cases : List (Nat × Arm)
  result : Bool → Driver.Status

private def literal : Tree → Option Nat
  | .node "IntegerLiteral 0:int" [] => some 0
  | .node "IntegerLiteral 1:int" [] => some 1
  | .node "IntegerLiteral 3:int" [] => some 3
  | .node "IntegerLiteral 4:int" [] => some 4
  | .node "IntegerLiteral 5:int" [] => some 5
  | .node "IntegerLiteral 255:int" [] => some 255
  | _ => none

private def width : Tree → Option Nat
  | .node "ImplicitValueInitExpr:const uint8_t" [] => some 0
  | .node "ImplicitCastExpr IntegralCast:uint8_t" [n] => literal n
  | _ => none

/-- Clang places the default initializer before the positional entries.
Interior holes have explicit zeros. The trailing holes use the default. -/
private def fixedTable : Tree → Option (List Nat)
  | .node "DeclStmt" [.node "VarDecl static fixed:const uint8_t[16]" [
      .node "InitListExpr:const uint8_t[16]" [.node "ArrayFiller"
        (.node "ImplicitValueInitExpr:const uint8_t" [] :: values)]]] => do
    guard (values.length ≤ 16)
    return (← values.mapM width) ++ List.replicate (16 - values.length) 0
  | _ => none

private def selector : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:unsigned int" [.node "DeclRefExpr ParmVarDecl op:unsigned int" []] =>
    true
  | _ => false

private def fixedWidth : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:uint8_t" [.node "ArraySubscriptExpr:const uint8_t" [
      .node "ImplicitCastExpr ArrayToPointerDecay:const uint8_t *"
        [.node "DeclRefExpr VarDecl fixed:const uint8_t[16]" []],op]] => selector op
  | _ => false

private def fallback : Tree → Option Unit
  | .node "DefaultStmt" [.node "BinaryOperator =:_Bool" [.node "DeclRefExpr VarDecl ok:_Bool" [],
      .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "BinaryOperator &&:int" [
        .node "ImplicitCastExpr IntegralCast:int" [width],skip]]]] => do
    guard (fixedWidth width && fixedWidth (← skipLength skip))
  | _ => none

private def special : Tree → Option Arm
  | .node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, unsigned int)"
        [.node "DeclRefExpr FunctionDecl skip_vector:_Bool (Reader *, unsigned int)" []],r,
      .node "ImplicitCastExpr IntegralCast:unsigned int" [n]] => do
    guard (DirectoryLoop.reader r)
    return .vector (← literal n)
  | .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "BinaryOperator &&:int" [
      read,.node "BinaryOperator ||:int" [
        .node "BinaryOperator !=:int" [.node "ImplicitCastExpr IntegralCast:int" [sel],tag],
        .node "BinaryOperator &&:int" [length,skip]]]] => do
    guard (byteRead "selector" read && byte "selector" sel &&
      byteRead "length" length && byte "length" (← skipLength skip))
    return .equal (← literal tag).toUInt8
  | _ => none

private def casesOf (resolve : String → Option Nat) : List Tree → Option (List (Nat × Arm))
  | .node "CaseStmt" [.node "ImplicitCastExpr IntegralCast:unsigned int"
      [.node "ConstantExpr:int" [.node label []]],
      .node "BinaryOperator =:_Bool" [.node "DeclRefExpr VarDecl ok:_Bool" [],body]] ::
      .node "BreakStmt" [] :: rest => do
    return (← resolve label,← special body) :: (← casesOf resolve rest)
  | [other,.node "BreakStmt" []] => do
    fallback other
    return []
  | _ => none

def decode (resolve : String → Option Nat) : Tree → Option Switch
  | .node "FunctionDecl static scan_base:Outcome (Reader *, unsigned int)" [
      .node "ParmVarDecl r:Reader *" [],.node "ParmVarDecl op:unsigned int" [],
      .node "CompoundStmt" [table,
        .node "DeclStmt" [.node "VarDecl selector:uint8_t" [],.node "VarDecl length:uint8_t" []],
        .node "DeclStmt" [.node "VarDecl ok:_Bool" []],
        .node "SwitchStmt" [op,.node "CompoundStmt" arms],ret]] => do
    guard (selector op)
    let (.node "ImplicitCastExpr IntegralCast:int" [.node "ImplicitCastExpr LValueToRValue:_Bool"
      [.node "DeclRefExpr VarDecl ok:_Bool" []]],result) ← HeaderOperand.decision ret | none
    return ⟨← fixedTable table,← casesOf resolve arms,result⟩
  | _ => none

def Switch.select (program : Switch) (op : Nat) : Format :=
  match program.cases.find? (fun (code,_) => code == op) with
  | some (_,arm) => .special arm
  | none => .fixed (program.widths[op]?.getD 0)

theorem round_trip (resolve : String → Option Nat) :
    decode resolve (RestrictedC.Verifier.Walk.scanBase.tree false) = decode resolve importedScanBase :=
  congrArg (decode resolve) RestrictedC.Verifier.Walk.scan_base_source.symm

end RegScript.CSource.BaseScan
