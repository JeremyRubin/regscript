import RegScript.CSource.Clang.Inverse
import RegScript.CSource.Walk.Calls
import RegScript.Verifier.Source.Walk

namespace RegScript.CSource.Walk
open Driver (StartBody Loop ReturnExpr)
open RestrictedC.Verifier.Walk (importedStartWalk importedWalk startHandler driverHandler)

set_option maxRecDepth 8192

/-- Decode the initializer in store order. The compound literal supplies
the program span and the reader position. The nested assignment writes
the same number of live loops and frames without touching either array. -/
private def extractStart : Tree → Option StartBody
  | .node "FunctionDecl static inline start_walk:void (WalkState *, RsSpan)" [
      .node "ParmVarDecl s:WalkState *" [],.node "ParmVarDecl program:RsSpan" [],
      .node "CompoundStmt" [
        .node "BinaryOperator =:Reader" [.node "MemberExpr ->reader:Reader" [a],
          .node "ImplicitCastExpr LValueToRValue:Reader" [.node "CompoundLiteralExpr:Reader"
            [.node "InitListExpr:Reader" [wire,.node "ImplicitCastExpr IntegralCast:size_t" [pos]]]]],
        .node "BinaryOperator =:unsigned int" [.node "MemberExpr ->depth:unsigned int" [b],
          .node "BinaryOperator =:unsigned int" [.node "MemberExpr ->loops:unsigned int" [c],
            .node "ImplicitCastExpr IntegralCast:unsigned int" [count]]],
        .node "BinaryOperator =:_Bool" [.node "MemberExpr ->definition:_Bool" [d],
          .node "ImplicitCastExpr IntegralToBoolean:_Bool" [flag]]]] => do
    guard (stateArg a && stateArg b && stateArg c && stateArg d && program wire)
    return ⟨(← bit pos).toNat.toUInt64,(← bit count).toNat.toUInt32,← bit flag⟩
  | _ => none

private def returning : Tree → Option ReturnExpr
  | .node "ImplicitCastExpr LValueToRValue:Outcome"
      [.node "DeclRefExpr VarDecl outcome:Outcome" []] => some .outcome
  | .node "ImplicitCastExpr IntegralCast:Outcome" [value] => (outcome value).map .constant
  | _ => none

private def condition : Tree → Option (Bool × Driver.Status)
  | .node op [.node "ImplicitCastExpr IntegralCast:unsigned int" [
      .node "ImplicitCastExpr LValueToRValue:Outcome" [.node "DeclRefExpr VarDecl outcome:Outcome" []]],
      .node "ImplicitCastExpr IntegralCast:unsigned int" [value]] => do
    let tag ← outcome value
    match op with
    | "BinaryOperator ==:int" => return (true,tag)
    | "BinaryOperator !=:int" => return (false,tag)
    | _ => none
  | _ => none

private def extractDriver : Tree → Option Loop
  | .node "FunctionDecl static walk:Outcome (Machine *, RsSpan, _Bool, Layout *)" [
      .node "ParmVarDecl m:Machine *" [],.node "ParmVarDecl program:RsSpan" [],
      .node "ParmVarDecl scan:_Bool" [],.node "ParmVarDecl layout:Layout *" [],
      .node "CompoundStmt" [
        .node "DeclStmt" [.node "VarDecl s:WalkState" []],start,
        .node "DeclStmt" [.node "VarDecl outcome:Outcome" []],
        .node "DoStmt" [.node "CompoundStmt" [.node "BinaryOperator =:Outcome"
          [.node "DeclRefExpr VarDecl outcome:Outcome" [],step]],test],
        .node "ReturnStmt" [ret]]] => do
    guard (startCall program start && stepCall program scanArg layoutArg step)
    let (equal,tag) ← condition test
    return ⟨equal,tag,← returning ret⟩
  | _ => none

def decodeStart := decodeHandler extractStart startHandler
def decodeDriver := decodeHandler extractDriver driverHandler

/-- The initializer grammar admits the two bit literals at each integer
store. The loop grammar covers every comparison and return expression. -/
theorem start_iff (tree : Tree) (p : StartBody) (pos : p.position = 0 ∨ p.position = 1)
    (depth : p.depthAndLoops = 0 ∨ p.depthAndLoops = 1) :
    decodeStart tree = some p ↔ tree = (startHandler p).tree false := by
  apply decodeHandler.exact_iff
  rcases p with ⟨offset,count,flag⟩
  dsimp only at pos depth
  rcases pos with rfl | rfl <;> rcases depth with rfl | rfl <;> cases flag <;> rfl

theorem driver_iff (tree : Tree) (p : Loop) :
    decodeDriver tree = some p ↔ tree = (driverHandler p).tree false := by
  apply decodeHandler.exact_iff
  rcases p with ⟨eq,tag,ret⟩
  cases ret with
  | outcome => cases eq <;> cases tag <;> rfl
  | constant result => cases eq <;> cases tag <;> cases result <;> rfl

theorem initial_eq : decodeStart importedStartWalk = some Driver.startBody := by rfl
theorem driver_eq : decodeDriver importedWalk = some Driver.driver := by rfl

end RegScript.CSource.Walk
