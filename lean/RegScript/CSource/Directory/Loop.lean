import RegScript.CSourceTree

namespace RegScript.CSource.DirectoryLoop

def reject : Tree → Option Tree
  | .node "IfStmt" [test,.node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
      [.node "IntegerLiteral 0:int" []]]] => some test
  | _ => none

def machine : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:Machine *" [.node "DeclRefExpr ParmVarDecl m:Machine *" []] => true
  | _ => false

def reader : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:Reader *" [.node "DeclRefExpr ParmVarDecl r:Reader *" []] => true
  | _ => false

def index : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:uint32_t" [.node "DeclRefExpr VarDecl i:uint32_t" []] => true
  | _ => false

def count (ty : String) : Tree → Bool
  | .node cast [.node name []] =>
    cast == "ImplicitCastExpr LValueToRValue:" ++ ty && name == "DeclRefExpr VarDecl count:" ++ ty
  | _ => false

def readWord (target : String) : Tree → Bool
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, uint32_t *)"
        [.node "DeclRefExpr FunctionDecl rs_uleb32:_Bool (Reader *, uint32_t *)" []],r,
      .node "UnaryOperator &:uint32_t *" [.node out []]]] =>
    reader r && out == "DeclRefExpr VarDecl " ++ target ++ ":uint32_t"
  | _ => false

def debitCount (ty : String) : Tree → Bool
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, size_t)"
        [.node "DeclRefExpr FunctionDecl debit:_Bool (Machine *, size_t)" []],m,
      .node "ImplicitCastExpr IntegralCast:size_t" [n]]] => machine m && count ty n
  | _ => false

/-- Each pass starts at zero and advances by one. The bank and routine
limits keep the final increment in range even on the longest pass. -/
def counted (ty : String) : Tree → Option (List Tree)
  | .node "ForStmt" [
      .node "DeclStmt" [.node "VarDecl i:uint32_t" [.node "ImplicitCastExpr IntegralCast:uint32_t"
        [.node "IntegerLiteral 0:int" []]]],.node "Empty" [],
      .node "BinaryOperator <:int" [i,n],
      .node "UnaryOperator ++:uint32_t" [.node "DeclRefExpr VarDecl i:uint32_t" []],
      .node "CompoundStmt" body] => do
    guard (index i && count ty n)
    return body
  | _ => none

end RegScript.CSource.DirectoryLoop
