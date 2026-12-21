import RegScript.CSource.Clang.Declarations
import RegScript.CSource.Header.Calls

namespace RegScript.CSource.HeaderOrdinary
open RestrictedC.Verifier (Expr Stmt)
open HeaderCall
open Driver (Status)

set_option maxRecDepth 8192

structure Handler where
  scanResult : Status → Status
  arguments : Nat → Nat → Nat × Nat

private def checkScan (name : String) (arg : Expr → Bool) : Expr → Bool
  | .call "Outcome" (.convert .function "Outcome (*)(Reader *, unsigned int)"
      (.fn target "Outcome (Reader *, unsigned int)")) [r,x] =>
    target == name && reader r && arg x
  | _ => false

private def handler (name : String) (arg : Expr → Bool) : Expr → Option (Nat → Nat → Nat × Nat)
  | .unary "!" "int" (.call "_Bool"
      (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int, unsigned int)"
        (.fn target "_Bool (Machine *, Reader *, unsigned int, unsigned int)")) [m,r,a,b]) => do
    guard (target == name && machine m && reader r)
    parameters arg a b
  | _ => none

private def compareStatus (operand : Expr → Bool) : Expr → Option (Status → Bool)
  | .op op "int" (.convert .integral "unsigned int" x) (.convert .integral "unsigned int" y) => do
    guard (operand x)
    let target ← HeaderOutcome.status y
    match op with
    | "==" => return fun s => decide (s = target)
    | "!=" => return fun s => decide (s ≠ target)
    | _ => none
  | _ => none

def decodeBase : Stmt → Option Handler
  | .branch flag (.block [check]) exec => do
    guard (scan flag)
    let bad ← compareStatus (checkScan "scan_base" (word "op")) (← HeaderOutcome.reject check)
    let args ← handler "rs_base_op" (word "op") (← HeaderOutcome.reject exec)
    return ⟨fun s => if bad s then .invalid else .complete,args⟩
  | _ => none

private def localStatus : Expr → Bool
  | .load (.var "status" "Outcome") => true
  | _ => false

private def signature : Expr → Bool
  | .unary "!" "int" (.call "_Bool"
      (.convert .function "_Bool (*)(Machine *, Reader *, RsSpan, uint32_t, const uint8_t *)"
        (.fn "signature_site" "_Bool (Machine *, Reader *, RsSpan, uint32_t, const uint8_t *)"))
      [m,r,.load (.param "program" "RsSpan"),.load (.var "position" "uint32_t"),
        .convert .noop "const uint8_t *" ords]) =>
    machine m && reader r && ordinals ords
  | _ => false

structure Policy extends Handler where
  forbidden : Bool → Nat → Bool
  isSite : Nat → Bool

private def siteTest : Expr → Option (Nat → Bool)
  | .op op "int" (.convert .integral "int" k) (.enumVal "P_SIGSITE") => do
    guard (byte "kind" k)
    compareCode op (cEnumValue! "P_SIGSITE")
  | _ => none

def decodePolicy (kindRead forbidden arm : Stmt) : Option Policy := do
  guard (readFailed "rs_byte" "uint8_t" "kind" (← HeaderOutcome.reject kindRead))
  let .op "&&" "int" (.convert .integral "int" isDef) site ← HeaderOutcome.reject forbidden | none
  guard (definition isDef)
  let blocked ← siteTest site
  let .branch flag (.block [.declare [⟨"status","Outcome",some call,none,false⟩],
      .branch cmp (.ret status) .absent]) (.branch kind (.block [sig]) exec) := arm | none
  guard (scan flag && checkScan "scan_policy" kindArg call && localStatus status)
  let early ← compareStatus localStatus cmp
  let isSite ← siteTest kind
  guard (signature (← HeaderOutcome.reject sig))
  let args ← handler "rs_policy_op" kindArg (← HeaderOutcome.reject exec)
  return ⟨⟨fun s => if early s then s else .complete,args⟩,fun defn k => defn && blocked k,isSite⟩

open HeaderArms (arms)

theorem base_decoded : (decodeBase arms.base).isSome = true := by rfl
theorem policy_decoded : (decodePolicy arms.kind arms.site arms.policy).isSome = true := by rfl

def base := (decodeBase arms.base).get base_decoded
def policy := (decodePolicy arms.kind arms.site arms.policy).get policy_decoded

theorem base_args (op dst : Nat) : base.arguments op dst = (op,dst) := by rfl
theorem policy_args (kind dst : Nat) : policy.arguments kind dst = (kind,dst) := by rfl

theorem forbidden_eq (defn : Bool) (k : Nat) :
    policy.forbidden defn k = (defn && k == 0x1b) := by rfl

theorem site_eq (k : Nat) : policy.isSite k = (k == 0x1b) := by rfl

/-- Only a policy scan can pass a success marker through this part of
the header. A non-complete base scan always invalidates the program. -/
theorem base_result (s : Status) :
    base.scanResult s = if s = .complete then .complete else .invalid := by cases s <;> rfl

theorem policy_result (s : Status) : policy.scanResult s = s := by cases s <;> rfl

end RegScript.CSource.HeaderOrdinary
