import RegScript.CSource.Walk.Calls
import RegScript.Verifier.Source.Walk

namespace RegScript.CSource.FrameOperand
open DirectoryLoop (reader)

/-- Unlike walk_header, both entry helpers take the reader as a parameter. -/
def pos : Tree → Bool
  | .node "MemberExpr ->pos:size_t" [r] => reader r
  | _ => false

def len : Tree → Bool
  | .node "MemberExpr .len:size_t" [.node "MemberExpr ->bytes:RsSpan" [r]] => reader r
  | _ => false

def load (field : Tree → Bool) : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:size_t" [x] => field x
  | _ => false

def word (name : String) : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:uint32_t" [.node decl []] =>
    decl == "DeclRefExpr VarDecl " ++ name ++ ":uint32_t"
  | _ => false

def parameter (name : String) : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:uint8_t" [.node decl []] =>
    decl == "DeclRefExpr ParmVarDecl " ++ name ++ ":uint8_t"
  | _ => false

/-- Clang lists the initializers in field order, including implicit
zeros. The parent end must come from the reader before it is narrowed. -/
def assignment : Tree → Option (Tree × Tree × Tree × Tree)
  | .node "BinaryOperator =:Frame" [.node "UnaryOperator *:Frame" [
      .node "ImplicitCastExpr LValueToRValue:Frame *" [.node "DeclRefExpr ParmVarDecl f:Frame *" []]],
      .node "ImplicitCastExpr LValueToRValue:Frame" [.node "CompoundLiteralExpr:Frame" [
        .node "InitListExpr:Frame" [.node "CStyleCastExpr IntegralCast:uint32_t" [limit],a,b,c,d]]]] => do
    guard (load len limit)
    return (a,b,c,d)
  | _ => none

def storeLimit : Tree → Option Tree
  | .node "BinaryOperator =:size_t" [field,.node "ImplicitCastExpr IntegralCast:size_t" [value]] => do
    guard (len field)
    return value
  | _ => none

end RegScript.CSource.FrameOperand
