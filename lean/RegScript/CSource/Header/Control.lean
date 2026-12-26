import RegScript.CSource.Header.Calls
import RegScript.RoutineDepth

namespace RegScript.CSource.HeaderControl
open RestrictedC.Verifier (Expr Stmt)
open HeaderCall

set_option maxRecDepth 8192

/-- First depth at which entry is forbidden. The comparison is on
the loop count for REPEAT and on depth minus loop count for IF. -/
private def threshold (operand : Expr → Bool) (name : String) (limit : Nat) :
    Expr → Option Nat
  | .op op "int" x (.convert .integral "unsigned int" (.enumVal label)) => do
    guard (operand x && label == name)
    match op with
    | ">=" => return limit
    | ">" => return limit + 1
    | _ => none
  | _ => none

private def checks (check : Stmt) : Option (Expr × Expr × Expr × Expr) := do
  let .op "||" "int" (.op "||" "int" (.op "||" "int" depth a) b) c ← HeaderOutcome.reject check | none
  return (depth,a,b,c)

structure RepeatPlan where
  limit : Nat
  tooLong : Nat → Nat → Bool
  charge : Nat → Nat → Nat
  last : UInt8 → UInt8 → UInt8
  length : UInt8 → UInt8 → UInt8

private def bound : Expr → Option (Nat → Nat → Bool)
  | .op op "int" (.convert .integral "size_t" len) (.op "-" "size_t"
      (.load (.dot "len" "size_t" (.arrow "bytes" "RsSpan" endReader)))
      (.load (.arrow "pos" "size_t" posReader))) => do
    guard (byte "length" len && reader endReader && reader posReader)
    match op with
    | ">" => return fun n room => decide (n > room)
    | ">=" => return fun n room => decide (n ≥ room)
    | _ => none
  | _ => none

private def operand (e : Expr) : Option (α → α → α) :=
  if byte "last_ordinal" e then some fun last _ => last
  else if byte "length" e then some fun _ length => length
  else none

private def charge : Expr → Option (Nat → Nat → Nat)
  | .op "&&" "int" (.unary "!" "int" flag) (.unary "!" "int" (.call "_Bool"
      (.convert .function "_Bool (*)(Machine *, uint8_t)"
        (.fn "charge_repeat" "_Bool (Machine *, uint8_t)")) [m,x])) => do
    guard (scan flag && machine m)
    operand x
  | _ => none

private def enterRepeat : Stmt → Option (Expr × Expr)
  | .eval (.call "void"
      (.convert .function "void (*)(Machine *, Reader *, Frame *, uint8_t *, uint8_t, uint8_t, _Bool)"
        (.fn "enter_repeat" "void (Machine *, Reader *, Frame *, uint8_t *, uint8_t, uint8_t, _Bool)"))
      [m,r,f,.unary "&" "uint8_t *" (.index "uint8_t" base idx),a,b,flag]) => do
    guard (machine m && reader r && addressFrame f && ordinals base && counter "loops" idx && scan flag)
    return (a,b)
  | _ => none

def decodeRepeat : Stmt → Option RepeatPlan
  | .block [.declare [⟨"last_ordinal","uint8_t",none,none,false⟩,⟨"length","uint8_t",none,none,false⟩],
      check,fee,enter,depth,loops] => do
    let (full,x,y,len) ← checks check
    guard (readFailed "rs_byte" "uint8_t" "last_ordinal" x &&
      readFailed "rs_byte" "uint8_t" "length" y && increment "depth" depth && increment "loops" loops)
    let (a,b) ← enterRepeat enter
    let limit ← threshold (counter "loops") "MAX_REPEAT" RoutineDepth.repeatLimit full
    return ⟨limit,← bound len,← charge (← HeaderOutcome.reject fee),← operand a,← operand b⟩
  | _ => none

structure BranchPlan where
  limit : Nat
  yes : Nat → Nat → Nat
  no : Nat → Nat → Nat

private def ifs : Expr → Bool
  | .op "-" "unsigned int" a b => counter "depth" a && counter "loops" b
  | _ => false

private def size : Expr → Option (Nat → Nat → Nat)
  | .load (.var "yes" "uint64_t") => some fun yes _ => yes
  | .load (.var "no" "uint64_t") => some fun _ no => no
  | _ => none

private def enterBranch : Expr → Option (Expr × Expr)
  | .unary "!" "int" (.call "_Bool"
      (.convert .function "_Bool (*)(Machine *, Reader *, Frame *, uint8_t, uint64_t, uint64_t, _Bool)"
        (.fn "enter_branch" "_Bool (Machine *, Reader *, Frame *, uint8_t, uint64_t, uint64_t, _Bool)"))
      [m,r,f,selector,a,b,flag]) => do
    guard (machine m && reader r && addressFrame f && byte "selector" selector && scan flag)
    return (a,b)
  | _ => none

def decodeBranch : Stmt → Option BranchPlan
  | .block [.declare [⟨"selector","uint8_t",none,none,false⟩],
      .declare [⟨"yes","uint64_t",none,none,false⟩,⟨"no","uint64_t",none,none,false⟩],
      check,depth,.ret (.convert .integral "Outcome" (.enumVal "COMPLETE"))] => do
    let .op "||" "int" (.op "||" "int" (.op "||" "int" (.op "||" "int" full x) y) z) enter ←
      HeaderOutcome.reject check | none
    guard (readFailed "rs_byte" "uint8_t" "selector" x &&
      readFailed "rs_compact" "uint64_t" "yes" y &&
      readFailed "rs_compact" "uint64_t" "no" z && increment "depth" depth)
    let (a,b) ← enterBranch enter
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
