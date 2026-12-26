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

private def arguments (name : String) (arg : Expr → Bool) (exec : Stmt) :
    Option (Nat → Nat → Nat × Nat) := do
  let (.convert .integral "int" (.call "_Bool"
      (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int, unsigned int)"
        (.fn target "_Bool (Machine *, Reader *, unsigned int, unsigned int)")) [m,r,a,b]),result) ←
      HeaderOutcome.decision exec | none
  let validReader := if name == "rs_base_op" then reader r else
      match r with | .load (.param "r" "Reader *") => true | _ => false
  guard (target == name && machine m && validReader &&
    decide (result true = .complete) && decide (result false = .invalid))
  parameters arg a b

def decodeBase : Stmt → Option Handler
  | .branch (.unary "!" "int" flag) exec .absent => do
    guard (scan flag)
    return ⟨id,← arguments "rs_base_op" (word "op") exec⟩
  | _ => none

def decodePolicy (kindRead arm : Stmt) : Option Handler := do
  let .unary "!" "int" (.call "_Bool" (.convert .function _ (.fn "rs_byte" _))
      [.load (.param "r" "Reader *"),.unary "&" "uint8_t *" (.var "kind" "uint8_t")]) ←
    HeaderOutcome.reject kindRead | none
  let .block [.branch flag (.ret (.call "Outcome" (.convert .function _ (.fn "scan_policy" _))
      [.load (.param "r" "Reader *"),k])) .absent, exec] := arm | none
  guard (scan flag && kindArg k)
  return ⟨id,← arguments "rs_policy_op" kindArg exec⟩

open HeaderArms (arms)

theorem base_decoded : (decodeBase arms.base).isSome = true := by rfl
theorem policy_decoded : (decodePolicy arms.kind arms.policy).isSome = true := by rfl

def base := (decodeBase arms.base).get base_decoded
def policy := (decodePolicy arms.kind arms.policy).get policy_decoded

theorem base_args (op dst : Nat) : base.arguments op dst = (op,dst) := by rfl
theorem policy_args (kind dst : Nat) : policy.arguments kind dst = (kind,dst) := by rfl

theorem base_result (s : Status) :
    base.scanResult s = s := by rfl

theorem policy_result (s : Status) : policy.scanResult s = s := by cases s <;> rfl

end RegScript.CSource.HeaderOrdinary
