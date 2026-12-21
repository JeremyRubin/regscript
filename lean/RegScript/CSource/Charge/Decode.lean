import RegScript.ChargeTrees

namespace RegScript.CSource.Charge.Decode
open RestrictedC

/-- The current tariff uses one as its rounding adjustment. -/
def size : Tree → Option SizeExpr
  | .node "ImplicitCastExpr LValueToRValue:size_t" [.node "DeclRefExpr ParmVarDecl n:size_t" []] =>
    some .length
  | .node "ImplicitCastExpr LValueToRValue:size_t" [.node "DeclRefExpr ParmVarDecl width:size_t" []] =>
    some .width
  | .node "ImplicitCastExpr IntegralCast:size_t" [.node "IntegerLiteral 1:int" []] => some (.lit 1)
  | .node "BinaryOperator +:size_t" [a,b] => do return .add (← size a) (← size b)
  | .node "BinaryOperator -:size_t" [a,b] => do return .sub (← size a) (← size b)
  | .node "BinaryOperator /:size_t" [a,b] => do return .div (← size a) (← size b)
  | _ => none

def units : Tree → Option SizeExpr
  | .node "FunctionDecl static inline units:size_t (size_t, size_t)" [
      .node "ParmVarDecl n:size_t" [],.node "ParmVarDecl width:size_t" [],
      .node "CompoundStmt" [.node "ReturnStmt" [expr]]] => size expr
  | _ => none

private def machine : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:Machine *" [.node "DeclRefExpr ParmVarDecl m:Machine *" []] => true
  | _ => false

private def amount : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:size_t" [.node "DeclRefExpr ParmVarDecl n:size_t" []] => true
  | _ => false

private def field : Tree → Option ChargeField
  | .node name [.node "MemberExpr ->result:RsResult" [m]] => do
    guard (machine m)
    match name with
    | "MemberExpr .spent:uint32_t" => return .spent
    | "MemberExpr .remaining:uint32_t" => return .remaining
    | _ => none
  | _ => none

private def load : Tree → Option ChargeField
  | .node "ImplicitCastExpr LValueToRValue:uint32_t" [f] => field f
  | _ => none

private def promoted : Bool → Tree → Option ChargeField
  | true,t => load t
  | false,.node "ImplicitCastExpr IntegralCast:size_t" [t] => load t
  | _,_ => none

private def cast : Bool → Tree → Bool
  | true,.node "CStyleCastExpr NoOp:uint32_t" [n]
  | false,.node "CStyleCastExpr IntegralCast:uint32_t" [n] => amount n
  | _,_ => false

private def result : Tree → Option Bool
  | .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "IntegerLiteral 0:int" []]] =>
    some false
  | .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "IntegerLiteral 1:int" []]] =>
    some true
  | _ => none

def statement (sameType : Bool) : Tree → Option DebitStmt
  | .node "IfStmt" [.node "BinaryOperator >:int" [n,counter],ret] => do
    guard (amount n)
    return .returnIfGreater (← promoted sameType counter) (← result ret)
  | .node "CompoundAssignOperator +=:uint32_t" [f,n] => do
    guard (cast sameType n)
    return .add (← field f)
  | .node "CompoundAssignOperator -=:uint32_t" [f,n] => do
    guard (cast sameType n)
    return .sub (← field f)
  | t => DebitStmt.ret <$> result t

def debit (sameType : Bool) : Tree → Option (List DebitStmt)
  | .node "FunctionDecl static inline debit:_Bool (Machine *, size_t)" [
      .node "ParmVarDecl m:Machine *" [],.node "ParmVarDecl n:size_t" [],
      .node "CompoundStmt" body] => body.mapM (statement sameType)
  | _ => none

private def length : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:uint8_t" [.node "DeclRefExpr ParmVarDecl length:uint8_t" []] =>
    true
  | _ => false

def test : Tree → Option RepeatTest
  | .node "BinaryOperator &&:int" [a,b] => do return .andThen (← test a) (← test b)
  | .node "ImplicitCastExpr IntegralCast:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, size_t)"
        [.node "DeclRefExpr FunctionDecl debit:_Bool (Machine *, size_t)" []],m,
      .node "CallExpr:size_t" [
        .node "ImplicitCastExpr FunctionToPointerDecay:size_t (*)(size_t, size_t)"
          [.node "DeclRefExpr FunctionDecl units:size_t (size_t, size_t)" []],
        .node "ImplicitCastExpr IntegralCast:size_t" [n],
        .node "ImplicitCastExpr IntegralCast:size_t" [.node "IntegerLiteral 8:int" []]]]] => do
    guard (machine m && length n)
    return .debitUnits 8
  | .node "ImplicitCastExpr IntegralCast:int" [n] => do
    guard (length n)
    return .nonempty
  | _ => none

def chargeRepeat : Tree → Option RepeatTest
  | .node "FunctionDecl static charge_repeat:_Bool (Machine *, uint8_t)" [
      .node "ParmVarDecl m:Machine *" [],.node "ParmVarDecl length:uint8_t" [],
      .node "CompoundStmt" [.node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [expr]]]] =>
    test expr
  | _ => none

end RegScript.CSource.Charge.Decode
