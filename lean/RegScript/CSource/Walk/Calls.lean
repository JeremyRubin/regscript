import RegScript.CSource.Directory.Loop
import RegScript.CSource.Walk.Outcome

namespace RegScript.CSource.Walk

def bit : Tree → Option Bool
  | .node "IntegerLiteral 0:int" [] => some false
  | .node "IntegerLiteral 1:int" [] => some true
  | _ => none

def program : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:RsSpan"
      [.node "DeclRefExpr ParmVarDecl program:RsSpan" []] => true
  | _ => false

def scanArg : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:_Bool"
      [.node "DeclRefExpr ParmVarDecl scan:_Bool" []] => true
  | _ => false

def stateArg : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:WalkState *"
      [.node "DeclRefExpr ParmVarDecl s:WalkState *" []] => true
  | _ => false

private def localAddress : Tree → Bool
  | .node "UnaryOperator &:WalkState *" [.node "DeclRefExpr VarDecl s:WalkState" []] => true
  | _ => false

def startCall (span : Tree → Bool) : Tree → Bool
  | .node "CallExpr:void" [
      .node "ImplicitCastExpr FunctionToPointerDecay:void (*)(WalkState *, RsSpan)"
        [.node "DeclRefExpr FunctionDecl start_walk:void (WalkState *, RsSpan)" []],p,wire] =>
    localAddress p && span wire
  | _ => false

/-- All three callers pass the same local to initialization and each step. -/
def stepCall (scan : Tree → Bool) : Tree → Bool
  | .node "CallExpr:Outcome" [
      .node "ImplicitCastExpr FunctionToPointerDecay:Outcome (*)(Machine *, _Bool, WalkState *)"
        [.node "DeclRefExpr FunctionDecl rs_walk_step:Outcome (Machine *, _Bool, WalkState *)" []],
      m,flag,p] =>
    DirectoryLoop.machine m && scan flag && localAddress p
  | _ => false

end RegScript.CSource.Walk
