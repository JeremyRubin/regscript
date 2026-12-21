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

def layoutArg : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:Layout *"
      [.node "DeclRefExpr ParmVarDecl layout:Layout *" []] => true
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

/-- All three callers pass the same local to initialization and each
step. The main driver forwards its two mode parameters. Both routine
walkers supply constants for these arguments. -/
def stepCall (span scan layout : Tree → Bool) : Tree → Bool
  | .node "CallExpr:Outcome" [
      .node "ImplicitCastExpr FunctionToPointerDecay:Outcome (*)(Machine *, RsSpan, _Bool, Layout *, WalkState *)"
        [.node "DeclRefExpr FunctionDecl walk_step:Outcome (Machine *, RsSpan, _Bool, Layout *, WalkState *)" []],
      m,wire,flag,query,p] =>
    DirectoryLoop.machine m && span wire && scan flag && layout query && localAddress p
  | _ => false

end RegScript.CSource.Walk
