import RegScript.CSource.Header.Arms
import RegScript.CSource.Header.Outcome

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

def compareCode (op : String) (value : Nat) : Option (Nat → Bool) :=
  match op with
  | "==" => some fun n => n == value
  | "!=" => some fun n => n != value
  | _ => none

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
    else if word "dst" e || (match e with | .load (.param "dst" "unsigned int") => true | _ => false) then some fun _ dst => dst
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

def addressFrame : Expr → Bool
  | .unary "&" "Frame *" (.index "Frame"
      (.convert .array "Frame *" (.arrow "frames" "Frame[36]" s)) idx) =>
    state s && counter "depth" idx
  | _ => false

def ordinals : Expr → Bool
  | .convert .array "uint8_t *" (.arrow "ordinals" "uint8_t[4]" s) => state s
  | _ => false

def increment (name : String) : Stmt → Bool
  | .eval (.unary "++" "unsigned int" (.arrow field "unsigned int" s)) =>
    field == name && state s
  | _ => false

end RegScript.CSource.HeaderCall
