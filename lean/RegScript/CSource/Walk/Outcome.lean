import RegScript.CSourceTree
import RegScript.WalkControl

namespace RegScript.CSource.Walk
open Driver (Status)

def outcome : Tree → Option Status
  | .node "DeclRefExpr EnumConstantDecl COMPLETE:int" [] => some .complete
  | .node "DeclRefExpr EnumConstantDecl SUCCESS_MARKER:int" [] => some .marker
  | .node "DeclRefExpr EnumConstantDecl INVALID:int" [] => some .invalid
  | .node "DeclRefExpr EnumConstantDecl WALK_MORE:int" [] => some .more
  | _ => none

def compareStatus (operand : Tree → Bool) : Tree → Option (Status → Bool)
  | .node op [.node "ImplicitCastExpr IntegralCast:unsigned int" [x],
              .node "ImplicitCastExpr IntegralCast:unsigned int" [y]] => do
    guard (operand x)
    let target ← outcome y
    match op with
    | "BinaryOperator ==:int" => return fun s => decide (s = target)
    | "BinaryOperator !=:int" => return fun s => decide (s ≠ target)
    | _ => none
  | _ => none

end RegScript.CSource.Walk
