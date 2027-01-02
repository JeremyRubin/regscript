import RegScript.CSource.Value.Operands

namespace RegScript.CSource.ValueOperand
open DirectoryLoop (machine reader)

/-- All ordinary value handlers receive the same three arguments. -/
def handler (name : String) : Tree → Option (List Tree)
  | .node decl [.node "ParmVarDecl m:Machine *" [],.node "ParmVarDecl r:Reader *" [],
      .node "ParmVarDecl dst:unsigned int" [],.node "CompoundStmt" body] => do
    guard (decl == "FunctionDecl static " ++ name ++ ":_Bool (Machine *, Reader *, unsigned int)")
    return body
  | _ => none

def readByte (name : String) : Tree → Bool
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, uint8_t *)"
        [.node "DeclRefExpr FunctionDecl rs_byte:_Bool (Reader *, uint8_t *)" []],r,
      .node "UnaryOperator &:uint8_t *" [x]]] => reader r && variableRef name "uint8_t" x
  | _ => false

def operand (name : String) : Tree → Bool
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, Reader *, RsSpan *)"
        [.node "DeclRefExpr FunctionDecl rs_operand:_Bool (Machine *, Reader *, RsSpan *)" []],m,r,
      .node "UnaryOperator &:RsSpan *" [x]]] => machine m && reader r && variableRef name "RsSpan" x
  | _ => false

def source (name : String) : Tree → Option Tree
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, uint8_t, RsSpan *)"
        [.node "DeclRefExpr FunctionDecl rs_source:_Bool (Machine *, uint8_t, RsSpan *)" []],m,sel,
      .node "UnaryOperator &:RsSpan *" [x]]] => do
    guard (machine m && variableRef name "RsSpan" x)
    return sel
  | _ => none

/-- Packed selectors use the high bit for a mode or a width bit. -/
def maskedSource (name field : String) (arg : Tree) : Bool :=
  match source name arg with
  | some (.node "ImplicitCastExpr IntegralCast:uint8_t" [.node "BinaryOperator &:int" [
      .node "ImplicitCastExpr IntegralCast:int" [x],.node "IntegerLiteral 127:int" []]]) =>
      loaded field "uint8_t" x
  | _ => false

def debit : Tree → Option Tree
  | .node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, size_t)"
        [.node "DeclRefExpr FunctionDecl debit:_Bool (Machine *, size_t)" []],m,n] => do
    guard (machine m)
    return n
  | _ => none

def failedDebit : Tree → Option Tree
  | .node "UnaryOperator !:int" [call] => debit call
  | _ => none

def unitCall : Tree → Option (Tree × Nat)
  | .node "CallExpr:size_t" [
      .node "ImplicitCastExpr FunctionToPointerDecay:size_t (*)(size_t, size_t)"
        [.node "DeclRefExpr FunctionDecl units:size_t (size_t, size_t)" []],n,w] => do
    return (n, ← size w)
  | _ => none

def promoted (name : String) : Tree → Bool
  | .node "ImplicitCastExpr IntegralCast:int" [x] => loaded name "uint8_t" x
  | _ => false

def widened (name : String) : Tree → Bool
  | .node "ImplicitCastExpr IntegralCast:unsigned int" [x] => loaded name "uint8_t" x
  | _ => false

def extent (name : String) : Tree → Bool
  | .node "ImplicitCastExpr IntegralCast:size_t" [x] => loaded name "uint8_t" x
  | _ => false

def longer (name : String) : Tree → Option Nat
  | .node "BinaryOperator >:int" [len,n] => do
    guard (length (variableRef name "RsSpan") len)
    size n
  | _ => none

def writeWord : Tree → Option Tree
  | .node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, unsigned int, uint64_t, unsigned int, _Bool)"
        [.node "DeclRefExpr FunctionDecl write_uint:_Bool (Machine *, unsigned int, uint64_t, unsigned int, _Bool)" []],
      m,dst,value,w,.node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "IntegerLiteral 0:int" []]] => do
    guard (machine m && destination dst && loaded "width" "unsigned int" w)
    return value
  | _ => none

end RegScript.CSource.ValueOperand
