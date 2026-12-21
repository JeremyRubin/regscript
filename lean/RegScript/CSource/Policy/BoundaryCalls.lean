import RegScript.CSource.Policy.Reader

namespace RegScript.CSource.WordCall
open ValueOperand PolicyOperand

def input := variableRef "input" "RsSpan"
def value := loaded "value" "uint64_t"
def count := loaded "size" "size_t"
def out := array "out" 9

def format (v : Nat) : Tree → Bool
  | .node "BinaryOperator ==:int" [f,n] => promoted "format" f && literal n == some v
  | _ => false

def read (order : Tree → Bool) : Tree → Bool
  | .node "CallExpr:uint64_t" [
      .node "ImplicitCastExpr FunctionToPointerDecay:uint64_t (*)(RsSpan, _Bool)"
        [.node "DeclRefExpr FunctionDecl read_unsigned:uint64_t (RsSpan, _Bool)" []],
      x,.node "ImplicitCastExpr IntegralToBoolean:_Bool" [flag]] => load "RsSpan" input x && order flag
  | _ => false

def readInto (order : Tree → Bool) : Tree → Bool
  | .node "BinaryOperator =:uint64_t" [dst,call] => variableRef "value" "uint64_t" dst && read order call
  | _ => false

def write : Tree → Option Tree
  | .node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, unsigned int, uint64_t)"
        [.node "DeclRefExpr FunctionDecl write_word:_Bool (Machine *, unsigned int, uint64_t)" []],m,dst,x] => do
    guard (DirectoryLoop.machine m && destination dst)
    return x
  | _ => none

def encoded : Tree → Option (Tree × Tree × Tree)
  | .node "CallExpr:void" [
      .node "ImplicitCastExpr FunctionToPointerDecay:void (*)(uint8_t *, uint64_t, size_t, _Bool)"
        [.node "DeclRefExpr FunctionDecl encode_unsigned:void (uint8_t *, uint64_t, size_t, _Bool)" []],
      p,v,n,.node "ImplicitCastExpr IntegralToBoolean:_Bool" [flag]] => do
    guard (value v)
    return (p,n,flag)
  | _ => none

def storeSize : Tree → Option Tree
  | .node "BinaryOperator =:size_t" [dst,x] => do
    guard (variableRef "size" "size_t" dst)
    return x
  | _ => none

def signed (stmt : Tree) : Option Unit := do
  let .node "CallExpr:size_t" [
      .node "ImplicitCastExpr FunctionToPointerDecay:size_t (*)(uint8_t *, uint64_t)"
        [.node "DeclRefExpr FunctionDecl encode_script_number:size_t (uint8_t *, uint64_t)" []],p,x] ←
    storeSize stmt | none
  guard (out p && value x)

def width (op : String) : Tree → Option Nat
  | .node tag [len,w] => do
    guard (tag == "BinaryOperator " ++ op ++ ":int" && length input len)
    size w
  | _ => none

/-- Both load instructions stop at the first failed call, but they
place the debit on opposite sides of the input read. -/
def loadCalls (name : String) : Tree → Option (Tree × Tree × Tree)
  | .node "IfStmt" [test,.node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [
      .node "BinaryOperator &&:int" [.node "BinaryOperator &&:int" [
        .node "ImplicitCastExpr IntegralCast:int" [a],.node "ImplicitCastExpr IntegralCast:int" [b]],
        .node "ImplicitCastExpr IntegralCast:int" [c]]]]] => do
    guard (isKind "==" name test)
    return (a,b,← write c)
  | _ => none

def paid : Tree → Option (Tree × Tree)
  | .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [
      .node "BinaryOperator &&:int" [.node "ImplicitCastExpr IntegralCast:int" [pay],
        .node "ImplicitCastExpr IntegralCast:int" [call]]]] => do
    return (← debit pay,call)
  | _ => none

def surcharge : Tree → Option (Tree × Tree)
  | .node "ImplicitCastExpr IntegralCast:size_t" [.node "BinaryOperator +:int" [
      .node "IntegerLiteral 1:int" [],.node "BinaryOperator >:int" [x,n]]] => some (x,n)
  | _ => none

end RegScript.CSource.WordCall
