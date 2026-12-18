import RegScript.CSourceTree
import RegScript.ChargePrograms

namespace RegScript.RestrictedC
open CSource (Tree)

private def arg (name ty : String) : Tree :=
  .node ("ImplicitCastExpr LValueToRValue:" ++ ty) [.node s!"DeclRefExpr ParmVarDecl {name}:{ty}" []]

private def literal (k : Nat) : Tree := .node s!"IntegerLiteral {k}:int" []
private def cast (ty : String) (t : Tree) : Tree := .node ("ImplicitCastExpr IntegralCast:" ++ ty) [t]
private def returnBool (test : Tree) : Tree :=
  .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [test]]

private def SizeExpr.tree : SizeExpr → Tree
  | .length => arg "n" "size_t"
  | .width => arg "width" "size_t"
  | .lit n => cast "size_t" (literal n)
  | .add l r => .node "BinaryOperator +:size_t" [l.tree, r.tree]
  | .sub l r => .node "BinaryOperator -:size_t" [l.tree, r.tree]
  | .div l r => .node "BinaryOperator /:size_t" [l.tree, r.tree]

def unitsTree (p : SizeExpr) : Tree :=
  .node "FunctionDecl static inline units:size_t (size_t, size_t)" [
    .node "ParmVarDecl n:size_t" [], .node "ParmVarDecl width:size_t" [],
    .node "CompoundStmt" [.node "ReturnStmt" [p.tree]]]

private def ChargeField.tree (f : ChargeField) : Tree :=
  let name := match f with | .spent => "spent" | .remaining => "remaining"
  .node s!"MemberExpr .{name}:uint32_t" [.node "MemberExpr ->result:RsResult" [arg "m" "Machine *"]]

/-- When size_t and uint32_t name the same type, the comparison needs
no promotion and the explicit debit cast acts as a no-op. -/
private def DebitStmt.tree (sameType : Bool) (s : DebitStmt) : Tree :=
  let n := arg "n" "size_t"
  let kind := if sameType then "NoOp" else "IntegralCast"
  let amount := Tree.node s!"CStyleCastExpr {kind}:uint32_t" [n]
  match s with
  | .returnIfGreater f b =>
    let current := Tree.node "ImplicitCastExpr LValueToRValue:uint32_t" [f.tree]
    .node "IfStmt" [.node "BinaryOperator >:int" [
      n, if sameType then current else cast "size_t" current], returnBool (literal b.toNat)]
  | .add f => .node "CompoundAssignOperator +=:uint32_t" [f.tree, amount]
  | .sub f => .node "CompoundAssignOperator -=:uint32_t" [f.tree, amount]
  | .ret b => returnBool (literal b.toNat)

def debitTree (p : List DebitStmt) (sameType : Bool) : Tree :=
  .node "FunctionDecl static inline debit:_Bool (Machine *, size_t)" [
    .node "ParmVarDecl m:Machine *" [], .node "ParmVarDecl n:size_t" [],
    .node "CompoundStmt" (p.map (DebitStmt.tree sameType))]

private def RepeatTest.tree : RepeatTest → Tree
  | .nonempty => cast "int" (arg "length" "uint8_t")
  | .debitUnits width =>
    let units := Tree.node "CallExpr:size_t" [
      .node "ImplicitCastExpr FunctionToPointerDecay:size_t (*)(size_t, size_t)" [
        .node "DeclRefExpr FunctionDecl units:size_t (size_t, size_t)" []],
      cast "size_t" (arg "length" "uint8_t"), cast "size_t" (literal width)]
    cast "int" (.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, size_t)" [
        .node "DeclRefExpr FunctionDecl debit:_Bool (Machine *, size_t)" []],
      arg "m" "Machine *", units])
  | .andThen a b => .node "BinaryOperator &&:int" [a.tree, b.tree]

def chargeRepeatTree (p : RepeatTest) : Tree :=
  .node "FunctionDecl static charge_repeat:_Bool (Machine *, uint8_t)" [
    .node "ParmVarDecl m:Machine *" [], .node "ParmVarDecl length:uint8_t" [],
    .node "CompoundStmt" [returnBool p.tree]]

end RegScript.RestrictedC
