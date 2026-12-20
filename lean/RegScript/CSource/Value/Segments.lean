import RegScript.CSource.Value.Calls

namespace RegScript.CSource.ValueOperand

def table : Tree → Bool
  | .node "ImplicitCastExpr ArrayToPointerDecay:RsSpan *" [x] => variableRef "parts" "RsSpan[64]" x
  | _ => false

def segments : Tree → Bool
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, Reader *, RsSpan *, size_t *)"
        [.node "DeclRefExpr FunctionDecl rs_segments:_Bool (Machine *, Reader *, RsSpan *, size_t *)" []],
      m,r,parts,.node "UnaryOperator &:size_t *" [n]]] =>
    DirectoryLoop.machine m && DirectoryLoop.reader r && table parts && variableRef "count" "size_t" n
  | _ => false

end RegScript.CSource.ValueOperand
