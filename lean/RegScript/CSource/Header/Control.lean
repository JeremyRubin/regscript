import RegScript.CSource.Header.Calls
import RegScript.RoutineDepth

namespace RegScript.CSource.HeaderControl
open HeaderOperand

set_option maxRecDepth 8192

/-- First depth at which entry is forbidden. The comparison is on
the loop count for REPEAT and on depth minus loop count for IF. -/
private def threshold (operand : Tree → Bool) (name : String) (limit : Nat) :
    Tree → Option Nat
  | .node test [x,.node "ImplicitCastExpr IntegralCast:unsigned int" [.node decl []]] => do
    guard (operand x && decl == "DeclRefExpr EnumConstantDecl " ++ name ++ ":int")
    match test with
    | "BinaryOperator >=:int" => return limit
    | "BinaryOperator >:int" => return limit + 1
    | _ => none
  | _ => none

private def checks (check : Tree) : Option (Tree × Tree × Tree × Tree) := do
  let .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [
      .node "BinaryOperator ||:int" [depth,a],b],c] ← reject check | none
  return (depth,a,b,c)

structure RepeatPlan where
  limit : Nat
  tooLong : Nat → Nat → Bool
  charge : Nat → Nat → Nat
  last : UInt8 → UInt8 → UInt8
  length : UInt8 → UInt8 → UInt8

private def bound : Tree → Option (Nat → Nat → Bool)
  | .node test [.node "ImplicitCastExpr IntegralCast:size_t" [len],.node "BinaryOperator -:size_t" [
      .node "ImplicitCastExpr LValueToRValue:size_t" [endPos],
      .node "ImplicitCastExpr LValueToRValue:size_t" [pos]]] => do
    guard (byte "length" len && Walk.limit endPos && Walk.position pos)
    match test with
    | "BinaryOperator >:int" => return fun n room => decide (n > room)
    | "BinaryOperator >=:int" => return fun n room => decide (n ≥ room)
    | _ => none
  | _ => none

private def operand (t : Tree) : Option (α → α → α) :=
  if byte "last_ordinal" t then some fun last _ => last
  else if byte "length" t then some fun _ length => length
  else none

private def charge : Tree → Option (Nat → Nat → Nat)
  | .node "BinaryOperator &&:int" [.node "UnaryOperator !:int" [flag],
      .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
        .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, uint8_t)"
          [.node "DeclRefExpr FunctionDecl charge_repeat:_Bool (Machine *, uint8_t)" []],m,x]]] => do
    guard (Walk.scanArg flag && DirectoryLoop.machine m)
    operand x
  | _ => none

private def enterRepeat : Tree → Option (Tree × Tree)
  | .node "CallExpr:void" [
      .node "ImplicitCastExpr FunctionToPointerDecay:void (*)(Machine *, Reader *, Frame *, uint8_t *, uint8_t, uint8_t, _Bool)"
        [.node "DeclRefExpr FunctionDecl enter_repeat:void (Machine *, Reader *, Frame *, uint8_t *, uint8_t, uint8_t, _Bool)" []],
      m,r,f,.node "UnaryOperator &:uint8_t *" [.node "ArraySubscriptExpr:uint8_t" [base,idx]],a,b,flag] => do
    guard (DirectoryLoop.machine m && Walk.reader r && addressFrame f &&
      ordinals base && Walk.counter "loops" idx && Walk.scanArg flag)
    return (a,b)
  | _ => none

/-- HeaderLayout decodes the intervening layout stores. -/
def decodeRepeat : Tree → Option RepeatPlan
  | .node "CompoundStmt" [
      .node "DeclStmt" [.node "VarDecl last_ordinal:uint8_t" [],.node "VarDecl length:uint8_t" []],
      check,fee,enter,_,depth,loops] => do
    let (full,x,y,len) ← checks check
    guard (readFailed "rs_byte" "uint8_t" "last_ordinal" x &&
      readFailed "rs_byte" "uint8_t" "length" y && increment "depth" depth && increment "loops" loops)
    let (a,b) ← enterRepeat enter
    let limit ← threshold (Walk.counter "loops") "MAX_REPEAT" RoutineDepth.repeatLimit full
    return ⟨limit,← bound len,← charge (← reject fee),← operand a,← operand b⟩
  | _ => none

structure BranchPlan where
  limit : Nat
  yes : Nat → Nat → Nat
  no : Nat → Nat → Nat

private def ifs : Tree → Bool
  | .node "BinaryOperator -:unsigned int" [a,b] => Walk.counter "depth" a && Walk.counter "loops" b
  | _ => false

private def size : Tree → Option (Nat → Nat → Nat)
  | .node "ImplicitCastExpr LValueToRValue:uint64_t" [.node "DeclRefExpr VarDecl yes_size:uint64_t" []] =>
    some fun yes _ => yes
  | .node "ImplicitCastExpr LValueToRValue:uint64_t" [.node "DeclRefExpr VarDecl no_size:uint64_t" []] =>
    some fun _ no => no
  | _ => none

private def enterBranch : Tree → Option (Tree × Tree)
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, Reader *, Frame *, uint8_t, uint64_t, uint64_t, _Bool)"
        [.node "DeclRefExpr FunctionDecl enter_branch:_Bool (Machine *, Reader *, Frame *, uint8_t, uint64_t, uint64_t, _Bool)" []],
      m,r,f,selector,a,b,flag]] => do
    guard (DirectoryLoop.machine m && Walk.reader r && addressFrame f &&
      byte "selector" selector && Walk.scanArg flag)
    return (a,b)
  | _ => none

def decodeBranch : Tree → Option BranchPlan
  | .node "CompoundStmt" [.node "DeclStmt" [.node "VarDecl selector:uint8_t" []],
      .node "DeclStmt" [.node "VarDecl yes_size:uint64_t" [],.node "VarDecl no_size:uint64_t" []],
      check,enter,depth] => do
    let (full,x,y,z) ← checks check
    guard (readFailed "rs_byte" "uint8_t" "selector" x &&
      readFailed "rs_compact" "uint64_t" "yes_size" y &&
      readFailed "rs_compact" "uint64_t" "no_size" z && increment "depth" depth)
    let (a,b) ← enterBranch (← reject enter)
    return ⟨← threshold ifs "MAX_IF" RoutineDepth.conditionalLimit full,← size a,← size b⟩
  | _ => none

open HeaderArms (arms)

theorem repeat_decoded : (decodeRepeat arms.repeatBody).isSome = true := by rfl
theorem branch_decoded : (decodeBranch arms.branch).isSome = true := by rfl

def loop := (decodeRepeat arms.repeatBody).get repeat_decoded
def branch := (decodeBranch arms.branch).get branch_decoded

theorem loop_limit : loop.limit = 4 := by rfl
theorem branch_limit : branch.limit = 32 := by rfl

theorem too_long (n remaining : Nat) : loop.tooLong n remaining = true ↔ n > remaining :=
  decide_eq_true_iff

theorem charge_eq (last len : Nat) : loop.charge last len = len := by rfl
theorem loop_args (last len : UInt8) :
    (loop.last last len,loop.length last len) = (last,len) := by rfl

theorem branch_args (yes no : Nat) :
    (branch.yes yes no,branch.no yes no) = (yes,no) := by rfl

end RegScript.CSource.HeaderControl
