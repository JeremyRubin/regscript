import RegScript.Verifier.Programs.PolicySpec
import RegScript.CSource.Policy.Operands

namespace RegScript.CSource.Curves

namespace Argument
open ValueOperand

def curve : Tree → Bool
  | .node "MemberExpr ->curve:RsCurve" [m] => DirectoryLoop.machine m
  | _ => false

private def verifier : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:const RsVerifier *" [
      .node "MemberExpr ->v:const RsVerifier *" [m]] => DirectoryLoop.machine m
  | _ => false

def user : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:void *" [.node "MemberExpr ->user:void *const" [v]] => verifier v
  | _ => false

def callback (name args : String) : Tree → Bool
  | .node cast [.node field [v]] =>
    cast == "ImplicitCastExpr LValueToRValue:_Bool (*)(" ++ args ++ ")" &&
    field == "MemberExpr ->" ++ name ++ ":_Bool (*const)(" ++ args ++ ")" && verifier v
  | _ => false

def square (name : String) : Tree → Option Tree
  | .node "BinaryOperator *:size_t" [.node "BinaryOperator *:size_t" [factor,x],y] => do
    guard (loaded name "size_t" x && loaded name "size_t" y)
    return factor
  | _ => none

end Argument
end RegScript.CSource.Curves
