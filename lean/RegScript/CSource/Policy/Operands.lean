import RegScript.CSource.Clang.WordHandler
import RegScript.CSource.Value.Calls

namespace RegScript.CSource.PolicyOperand
open ValueOperand RestrictedC.Verifier

def literal : Tree → Option Nat
  | .node "IntegerLiteral 2:int" [] => some 2
  | .node "IntegerLiteral 5:int" [] => some 5
  | .node "IntegerLiteral 10:int" [] => some 10
  | .node "IntegerLiteral 9:int" [] => some 9
  | .node "IntegerLiteral 22:int" [] => some 22
  | .node "IntegerLiteral 31:int" [] => some 31
  | .node "IntegerLiteral 50:int" [] => some 50
  | .node "IntegerLiteral 66:int" [] => some 66
  | .node "IntegerLiteral 127:int" [] => some 127
  | .node "IntegerLiteral 199:int" [] => some 199
  | .node "IntegerLiteral 253:int" [] => some 253
  | .node "IntegerLiteral 254:int" [] => some 254
  | .node "IntegerLiteral 2999:int" [] => some 2999
  | .node "IntegerLiteral 65535:int" [] => some 65535
  | .node "IntegerLiteral 500000000:int" [] => some 500000000
  | t => number t

def castLiteral (ty : String) : Tree → Option Nat
  | .node cast [x] => do
    guard (cast == "ImplicitCastExpr IntegralCast:" ++ ty)
    literal x
  | _ => none

def kind := load "unsigned int" (param "kind" "unsigned int")

def isKind (op name : String) : Tree → Bool
  | .node tag [k,.node "ImplicitCastExpr IntegralCast:unsigned int" [.node label []]] =>
    kind k && tag == "BinaryOperator " ++ op ++ ":int" &&
      label == "DeclRefExpr EnumConstantDecl " ++ name ++ ":int"
  | _ => false

def arm (name : String) : Tree → Option Tree
  | .node "CaseStmt" [.node "ImplicitCastExpr IntegralCast:unsigned int"
      [.node "ConstantExpr:int" [.node label []]],body] => do
    guard (label == "DeclRefExpr EnumConstantDecl " ++ name ++ ":int")
    return body
  | _ => none

def fallback : Tree → Bool
  | .node "DefaultStmt" [.node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
      [.node "IntegerLiteral 0:int" []]]] => true
  | _ => false

def handler (name : String) : Tree → Option (List Tree)
  | .node decl [.node "ParmVarDecl m:Machine *" [],.node "ParmVarDecl r:Reader *" [],
      .node "ParmVarDecl kind:unsigned int" [],.node "ParmVarDecl dst:unsigned int" [],
      .node "CompoundStmt" body] => do
    guard (decl == "FunctionDecl static " ++ name ++ ":_Bool (Machine *, Reader *, unsigned int, unsigned int)")
    return body
  | _ => none

def promotedAt (span : Tree → Bool) : Tree → Option Tree
  | .node "ImplicitCastExpr IntegralCast:int" [byte] => byteAt span byte
  | _ => none

def signType : WordABI → String
  | .ulong => "unsigned long"
  | .ullong => "unsigned long long"

/-- Recover the actual type of SIGN_BIT from the promoted shift
and its left operand. The shift count itself is always an int. -/
def signBit : Tree → Option WordABI
  | .node tag [.node one [],.node "IntegerLiteral 63:int" []] =>
    [WordABI.ulong,.ullong].find? fun abi =>
      let ty := signType abi
      tag == "BinaryOperator <<:" ++ ty && one == "IntegerLiteral 1:" ++ ty
  | _ => none

end RegScript.CSource.PolicyOperand
