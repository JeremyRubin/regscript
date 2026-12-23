import RegScript.CSource.Walk.Calls

namespace RegScript.CSource.RoutineLoop
open Walk

/-- Scans can write the descriptor. Calls receive a const view of the
same fields. Both loops retain the original span across all steps. -/
inductive Pass where
  | scan
  | execute

def descriptor : Pass → Tree → Bool
  | .scan, .node "ImplicitCastExpr LValueToRValue:DequeRoutine *"
      [.node "DeclRefExpr ParmVarDecl def:DequeRoutine *" []] => true
  | .execute, .node "ImplicitCastExpr LValueToRValue:const DequeRoutine *"
      [.node "DeclRefExpr ParmVarDecl def:const DequeRoutine *" []] => true
  | _, _ => false

private def span (pass : Pass) : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:RsSpan" [.node field [p]] =>
    descriptor pass p && field == (match pass with
      | .scan => "MemberExpr ->body:RsSpan"
      | .execute => "MemberExpr ->body:const RsSpan")
  | _ => false

def setup (pass : Pass) (start : Tree) : Tree → Bool
  | .node "BinaryOperator =:_Bool" [
      .node "MemberExpr .definition:_Bool" [.node "DeclRefExpr VarDecl s:WalkState" []],
      .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "IntegerLiteral 1:int" []]] =>
    startCall (span pass) start
  | _ => false

private def mode (pass : Pass) : Tree → Bool
  | .node "ImplicitCastExpr IntegralToBoolean:_Bool" [x] =>
    bit x == some (match pass with | .scan => true | .execute => false)
  | _ => false

def counter (name : String) : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:unsigned int"
      [.node memberName [.node "DeclRefExpr VarDecl s:WalkState" []]] =>
    memberName == "MemberExpr ." ++ name ++ ":unsigned int"
  | _ => false

def caller (name : String) : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:unsigned int" [.node arg []] =>
    arg == "DeclRefExpr ParmVarDecl " ++ name ++ ":unsigned int"
  | _ => false

private def above : Pass → Tree → Option (Nat → Nat → Bool)
  | .scan, x => do
    guard (counter "depth" x)
    return fun _ depth => depth != 0
  | .execute, .node op [x,y] => do
    guard (counter "depth" x && caller "depth" y)
    match op with
    | "BinaryOperator >:int" => return fun floor depth => decide (depth > floor)
    | "BinaryOperator >=:int" => return fun floor depth => decide (depth ≥ floor)
    | _ => none
  | _, _ => none

private def unread : Tree → Option (UInt64 → UInt64 → Bool)
  | .node op [
      .node "ImplicitCastExpr LValueToRValue:size_t" [.node "MemberExpr .pos:size_t"
        [.node "MemberExpr .reader:Reader" [.node "DeclRefExpr VarDecl s:WalkState" []]]],
      .node "ImplicitCastExpr LValueToRValue:size_t" [.node "MemberExpr .len:size_t"
        [.node "MemberExpr .bytes:RsSpan" [.node "MemberExpr .reader:Reader"
          [.node "DeclRefExpr VarDecl s:WalkState" []]]]]] =>
    match op with
    | "BinaryOperator <:int" => some fun pos limit => decide (pos < limit)
    | "BinaryOperator <=:int" => some fun pos limit => decide (pos ≤ limit)
    | _ => none
  | _ => none

structure Loop where
  pending : Nat → Nat → UInt64 → UInt64 → Bool
  reject : Driver.Status → Bool

def decodeTest (pass : Pass) (test : Tree) (reject : Driver.Status → Bool) : Option Loop := do
  let .node op [left,right] := test | none
  let frames ← above pass left
  let bytes ← unread right
  match op with
  | "BinaryOperator ||:int" =>
    return ⟨fun floor depth pos limit => frames floor depth || bytes pos limit,reject⟩
  | "BinaryOperator &&:int" =>
    return ⟨fun floor depth pos limit => frames floor depth && bytes pos limit,reject⟩
  | _ => none

def decode (pass : Pass) (test check : Tree) : Option Loop := do
  decodeTest pass test (← compareStatus (stepCall (mode pass)) (← DirectoryLoop.reject check))

private def localStatus : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:Outcome" [.node "DeclRefExpr VarDecl status:Outcome" []] => true
  | _ => false

/-- The scanner propagates the exact step outcome on early return. -/
def decodeScan (test step check : Tree) : Option Loop := do
  guard (stepCall (mode .scan) step)
  let .node "IfStmt" [cond,.node "ReturnStmt" [result]] := check | none
  guard (localStatus result)
  decodeTest .scan test (← compareStatus localStatus cond)

end RegScript.CSource.RoutineLoop
