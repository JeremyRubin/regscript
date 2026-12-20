import RegScript.CSource.Header.Arms
import RegScript.CSource.Header.Outcome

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

namespace RegScript.CSource.HeaderCall
open RestrictedC.Verifier (Expr Stmt)

def machine : Expr → Bool
  | .load (.param "m" "Machine *") => true
  | _ => false

def reader : Expr → Bool
  | .load (.var "r" "Reader *") => true
  | _ => false

def state : Expr → Bool
  | .load (.param "s" "WalkState *") => true
  | _ => false

def scan : Expr → Bool
  | .load (.param "scan" "_Bool") => true
  | _ => false

def definition : Expr → Bool
  | .load (.arrow "definition" "_Bool" s) => state s
  | _ => false

def counter (name : String) : Expr → Bool
  | .load (.arrow field "unsigned int" s) => field == name && state s
  | _ => false

def byte (name : String) : Expr → Bool
  | .load (.var field "uint8_t") => field == name
  | _ => false

def word (name : String) : Expr → Bool
  | .load (.var field "unsigned int") => field == name
  | _ => false

def kindIs (name : String) : Expr → Bool
  | .op "==" "int" (.convert .integral "int" k) (.enumVal label) => byte "kind" k && label == name
  | _ => false

def kindArg : Expr → Bool
  | .convert .integral "unsigned int" k => byte "kind" k
  | _ => false

/-- Preserve both unsigned arguments, even when the C types permit
a permutation or reuse of one argument. -/
def parameters (opcode : Expr → Bool) (a b : Expr) : Option (Nat → Nat → Nat × Nat) := do
  let operand (e : Expr) : Option (Nat → Nat → Nat) :=
    if opcode e then some fun op _ => op
    else if word "dst" e then some fun _ dst => dst
    else none
  let first ← operand a
  let second ← operand b
  return fun op dst => (first op dst,second op dst)

/-- The caller passes a local reader pointer and the address of a
local of the requested type. Check both the callee and its decay. -/
def readFailed (fn ty name : String) : Expr → Bool
  | .unary "!" "int" (.call "_Bool" (.convert .function decay (.fn target signature))
      [r,.unary "&" ptr (.var dest localTy)]) =>
    reader r && target == fn && ptr == ty ++ " *" && dest == name && localTy == ty &&
    decay == "_Bool (*)(Reader *, " ++ ty ++ " *)" &&
    signature == "_Bool (Reader *, " ++ ty ++ " *)"
  | _ => false

end RegScript.CSource.HeaderCall
