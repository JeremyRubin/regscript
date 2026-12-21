import RegScript.CSource.Policy.Operands

namespace RegScript.CSource.PolicyOperand
open ValueOperand

def stream : Tree → Bool
  | .node "UnaryOperator &:Reader *" [.node "MemberExpr ->stream:Reader" [m]] => DirectoryLoop.machine m
  | _ => false

def compact (reader : Tree → Bool) (name : String) : Tree → Bool
  | .node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, uint64_t *)"
        [.node "DeclRefExpr FunctionDecl rs_compact:_Bool (Reader *, uint64_t *)" []],
      r,.node "UnaryOperator &:uint64_t *" [v]] => reader r && variableRef name "uint64_t" v
  | _ => false

def take (reader : Tree → Bool) (name : String) : Tree → Option Tree
  | .node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, size_t, RsSpan *)"
        [.node "DeclRefExpr FunctionDecl rs_take:_Bool (Reader *, size_t, RsSpan *)" []],
      r,n,.node "UnaryOperator &:RsSpan *" [dst]] => do
    guard (reader r && variableRef name "RsSpan" dst)
    return n
  | _ => none

end RegScript.CSource.PolicyOperand
