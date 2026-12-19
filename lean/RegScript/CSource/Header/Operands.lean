import RegScript.CSource.Walk.Calls

namespace RegScript.CSource.HeaderOperand

def word (name : String) : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:unsigned int" [.node decl []] =>
    decl == "DeclRefExpr VarDecl " ++ name ++ ":unsigned int"
  | _ => false

def byte (name : String) : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:uint8_t" [.node decl []] =>
    decl == "DeclRefExpr VarDecl " ++ name ++ ":uint8_t"
  | _ => false

def returns (tag : Driver.Status) : Tree → Bool
  | .node "ReturnStmt" [.node "ImplicitCastExpr IntegralCast:Outcome" [x]] =>
    decide (Walk.outcome x = some tag)
  | _ => false

end RegScript.CSource.HeaderOperand
