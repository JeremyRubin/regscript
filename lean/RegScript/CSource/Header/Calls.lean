import RegScript.CSource.Header.Arms

namespace RegScript.CSource.HeaderOperand
open Walk (reader stateArg)

def kindIs (name : String) : Tree → Bool
  | .node "BinaryOperator ==:int" [.node "ImplicitCastExpr IntegralCast:int" [x],.node decl []] =>
    byte "kind" x && decl == "DeclRefExpr EnumConstantDecl " ++ name ++ ":int"
  | _ => false

def kindArg : Tree → Bool
  | .node "ImplicitCastExpr IntegralCast:unsigned int" [x] => byte "kind" x
  | _ => false

/-- Preserve the order of the two unsigned arguments shared by the
base, policy and deque handlers, including the promotion of kind. -/
def parameters (opcode : Tree → Bool) (a b : Tree) : Option (Nat → Nat → Nat × Nat) := do
  let operand (t : Tree) : Option (Nat → Nat → Nat) :=
    if opcode t then some fun op _ => op
    else if word "dst" t then some fun _ dst => dst
    else none
  let first ← operand a
  let second ← operand b
  return fun op dst => (first op dst,second op dst)

def definition : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:_Bool" [.node "MemberExpr ->definition:_Bool" [s]] =>
    stateArg s
  | _ => false

def deques : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:Deques *" [.node "MemberExpr ->deques:Deques *" [m]] =>
    DirectoryLoop.machine m
  | _ => false

/-- The header passes a local reader pointer, whereas scan_deque_op
takes it as a parameter. The result must go to the named local. -/
def readCall (source : Tree → Bool) (fn ty name : String) : Tree → Bool
  | .node "CallExpr:_Bool" [.node decay [.node decl []],r,.node addr [.node target []]] =>
    source r &&
    decay == "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, " ++ ty ++ " *)" &&
    decl == "DeclRefExpr FunctionDecl " ++ fn ++ ":_Bool (Reader *, " ++ ty ++ " *)" &&
    addr == "UnaryOperator &:" ++ ty ++ " *" &&
    target == "DeclRefExpr VarDecl " ++ name ++ ":" ++ ty
  | _ => false

def readFailed (fn ty name : String) : Tree → Bool
  | .node "UnaryOperator !:int" [call] => readCall reader fn ty name call
  | _ => false

def reject : Tree → Option Tree
  | .node "IfStmt" [test,ret] => do
    guard (returns .invalid ret)
    return test
  | _ => none

/-- Read both return tags from the conditional expression. -/
def decision : Tree → Option (Tree × (Bool → Driver.Status))
  | .node "ReturnStmt" [.node "ImplicitCastExpr IntegralCast:Outcome"
      [.node "ConditionalOperator:int" [test,yes,no]]] => do
    let hit ← Walk.outcome yes
    let miss ← Walk.outcome no
    return (test,fun ok => if ok then hit else miss)
  | _ => none

def addressFrame : Tree → Bool
  | .node "UnaryOperator &:Frame *" [.node "ArraySubscriptExpr:Frame" [
      .node "ImplicitCastExpr ArrayToPointerDecay:Frame *"
        [.node "MemberExpr ->frames:Frame[36]" [s]],idx]] =>
    stateArg s && Walk.counter "depth" idx
  | _ => false

def ordinals : Tree → Bool
  | .node "ImplicitCastExpr ArrayToPointerDecay:uint8_t *"
      [.node "MemberExpr ->ordinals:uint8_t[4]" [s]] => stateArg s
  | _ => false

def increment (name : String) : Tree → Bool
  | .node "UnaryOperator ++:unsigned int" [.node member [s]] =>
    member == "MemberExpr ->" ++ name ++ ":unsigned int" && stateArg s
  | _ => false

end RegScript.CSource.HeaderOperand
