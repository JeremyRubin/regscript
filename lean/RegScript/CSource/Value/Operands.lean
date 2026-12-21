import RegScript.CSource.Directory.Loop

namespace RegScript.CSource.ValueOperand
open DirectoryLoop (machine reader)

/-- Integer literals admitted by the value handlers. The cast to the
destination type is checked separately at each use. -/
def number : Tree → Option Nat
  | .node "IntegerLiteral 0:int" [] => some 0
  | .node "IntegerLiteral 1:int" [] => some 1
  | .node "IntegerLiteral 3:int" [] => some 3
  | .node "IntegerLiteral 4:int" [] => some 4
  | .node "IntegerLiteral 8:int" [] => some 8
  | .node "IntegerLiteral 25:int" [] => some 25
  | .node "IntegerLiteral 32:int" [] => some 32
  | .node "IntegerLiteral 63:int" [] => some 63
  | .node "IntegerLiteral 64:int" [] => some 64
  | .node "IntegerLiteral 128:int" [] => some 128
  | .node "IntegerLiteral 129:int" [] => some 129
  | .node "IntegerLiteral 131:int" [] => some 131
  | .node "IntegerLiteral 255:int" [] => some 255
  | _ => none

def size : Tree → Option Nat
  | .node "ImplicitCastExpr IntegralCast:size_t" [n] => number n
  | _ => none

def param (name ty : String) : Tree → Bool
  | .node decl [] => decl == "DeclRefExpr ParmVarDecl " ++ name ++ ":" ++ ty
  | _ => false

def variableRef (name ty : String) : Tree → Bool
  | .node decl [] => decl == "DeclRefExpr VarDecl " ++ name ++ ":" ++ ty
  | _ => false

def load (ty : String) (ref : Tree → Bool) : Tree → Bool
  | .node cast [x] => cast == "ImplicitCastExpr LValueToRValue:" ++ ty && ref x
  | _ => false

def loaded (name ty : String) := load ty (variableRef name ty)

def length (span : Tree → Bool) : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:size_t" [.node "MemberExpr .len:size_t" [s]] => span s
  | _ => false

def data (span : Tree → Bool) : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:const uint8_t *"
      [.node "MemberExpr .data:const uint8_t *" [s]] => span s
  | _ => false

def byteAt (span : Tree → Bool) : Tree → Option Tree
  | .node "ImplicitCastExpr LValueToRValue:uint8_t" [
      .node "ArraySubscriptExpr:const uint8_t" [ptr,idx]] => do
    guard (data span ptr)
    return idx
  | _ => none

/-- The size_t counter visits each element in increasing order. -/
def counted (bound : Tree → Bool) : Tree → Option Tree
  | .node "ForStmt" [
      .node "DeclStmt" [.node "VarDecl i:size_t" [.node "ImplicitCastExpr IntegralCast:size_t"
        [.node "IntegerLiteral 0:int" []]]],.node "Empty" [],
      .node "BinaryOperator <:int" [i,n],
      .node "UnaryOperator ++:size_t" [.node "DeclRefExpr VarDecl i:size_t" []],body] => do
    guard (loaded "i" "size_t" i && bound n)
    return body
  | _ => none

def destination := load "unsigned int" (param "dst" "unsigned int")

def array (name : String) (n : Nat) : Tree → Bool
  | .node "ImplicitCastExpr ArrayToPointerDecay:uint8_t *" [a] =>
    variableRef name s!"uint8_t[{n}]" a
  | _ => false

def writeSpan (buffer : Tree → Bool) : Tree → Option Tree
  | .node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, unsigned int, RsSpan)"
        [.node "DeclRefExpr FunctionDecl rs_write_value:_Bool (Machine *, unsigned int, RsSpan)" []],
      m,dst,.node "ImplicitCastExpr LValueToRValue:RsSpan" [.node "CompoundLiteralExpr:RsSpan" [
        .node "InitListExpr:RsSpan" [.node "ImplicitCastExpr NoOp:const uint8_t *" [ptr],n]]]] => do
    guard (machine m && destination dst && buffer ptr)
    return n
  | _ => none

end RegScript.CSource.ValueOperand
