import RegScript.CSource.Value.Calls

namespace RegScript.CSource.HashOperand
open ValueOperand

def amount : Tree → Option Nat
  | .node "IntegerLiteral 2:int" [] => some 2
  | .node "IntegerLiteral 5:int" [] => some 5
  | .node "IntegerLiteral 31:int" [] => some 31
  | .node "IntegerLiteral 62:int" [] => some 62
  | .node "IntegerLiteral 1024:int" [] => some 1024
  | t => number t

def literalSize : Tree → Option Nat
  | .node "ImplicitCastExpr IntegralCast:size_t" [v] => amount v
  | _ => none

def asSize (name : String) : Tree → Bool
  | .node "ImplicitCastExpr IntegralCast:size_t" [v] => loaded name "unsigned int" v
  | _ => false

def blocks : Tree → Option Tree
  | .node "CallExpr:size_t" [
      .node "ImplicitCastExpr FunctionToPointerDecay:size_t (*)(size_t)"
        [.node "DeclRefExpr FunctionDecl blocks:size_t (size_t)" []],n] => some n
  | _ => none

def sha256 : Tree → Bool
  | .node "ImplicitCastExpr IntegralCast:RsHash" [
      .node "DeclRefExpr EnumConstantDecl RS_SHA256:int" []] => true
  | _ => false

def digest (alg parts out : Tree → Bool) : Tree → Option Tree
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, RsHash, const RsSpan *, size_t, uint8_t *)"
        [.node "DeclRefExpr FunctionDecl digest:_Bool (Machine *, RsHash, const RsSpan *, size_t, uint8_t *)" []],
      m,a,.node "ImplicitCastExpr NoOp:const RsSpan *" [p],n,dst]] => do
    guard (DirectoryLoop.machine m && alg a && parts p && out dst)
    return n
  | _ => none

def field (name : String) : Tree → Bool
  | .node member [.node "MemberExpr ->result:RsResult" [m]] =>
    member == "MemberExpr ." ++ name ++ ":uint32_t" && DirectoryLoop.machine m
  | _ => false

def addCalls : Tree → Option Tree
  | .node "CompoundAssignOperator += [unsigned int,unsigned int]:uint32_t" [f,n] => do
    guard (field "hash_calls" f)
    return n
  | _ => none

def addBlocks : Tree → Option Tree
  | .node "CompoundAssignOperator +=:uint32_t" [f,.node "CStyleCastExpr IntegralCast:uint32_t" [n]] => do
    guard (field "hash_blocks" f)
    return n
  | _ => none

def assignSpan (buffer : Tree → Bool) : Tree → Option (Tree × Tree)
  | .node "BinaryOperator =:RsSpan" [dst,.node "ImplicitCastExpr LValueToRValue:RsSpan" [
      .node "CompoundLiteralExpr:RsSpan" [.node "InitListExpr:RsSpan" [
        .node "ImplicitCastExpr NoOp:const uint8_t *" [ptr],n]]]] => do
    guard (buffer ptr)
    return (dst,n)
  | _ => none

def copy (dst src : Tree → Bool) : Tree → Option Tree
  | .node "CallExpr:void *" [
      .node "ImplicitCastExpr FunctionToPointerDecay:void *(*)(void *, const void *, unsigned long)"
        [.node "DeclRefExpr FunctionDecl memcpy:void *(void *, const void *, unsigned long)" []],
      .node "ImplicitCastExpr BitCast:void *" [out],.node "ImplicitCastExpr BitCast:const void *" [input],n] => do
    guard (dst out && src input)
    return n
  | _ => none

end RegScript.CSource.HashOperand
