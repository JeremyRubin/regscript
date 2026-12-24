import RegScript.CSource.Header.Packed
import RegScript.CSource.Header.Calls

namespace RegScript.CSource.HeaderBank
open RestrictedC.Verifier (Expr Stmt)
open HeaderCall

set_option maxRecDepth 8192

structure Plan where
  rejects : Nat → Nat → Bool
  arguments : Nat → Nat → Nat × Nat
  result : Bool → Driver.Status

private def reserved : Expr → Option (Nat → Nat → Bool)
  | .op op "int" dst (.convert .integral "unsigned int" (.enumVal "RS_REGISTERS")) => do
    let .load (.param "dst" "unsigned int") := dst | none
    match op with
    | "==" => return fun d n => d == n
    | "!=" => return fun d n => d != n
    | _ => none
  | _ => none

private def scanCall : Expr → Bool
  | .convert .integral "int" (.call "_Bool" (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int)"
      (.fn "scan_deque_op" "_Bool (Machine *, Reader *, unsigned int)")) [m,r,k]) =>
    machine m && (match r with | .load (.param "r" "Reader *") => true | _ => false) && kindArg k
  | _ => false

private def execute : Expr → Option (Nat → Nat → Nat × Nat)
  | .convert .integral "int" (.call "_Bool"
      (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int, unsigned int)"
        (.fn "rs_deque_op" "_Bool (Machine *, Reader *, unsigned int, unsigned int)")) [m,r,a,b]) => do
    let .load (.param "r" "Reader *") := r | none
    guard (machine m)
    match a,b with
    | _,.load (.param "dst" "unsigned int") =>
      guard (kindArg a)
      return fun kind dst => (kind,dst)
    | .load (.param "dst" "unsigned int"),_ =>
      guard (kindArg b)
      return fun kind dst => (dst,kind)
    | _,_ => none
  | _ => none

def decode : Stmt → Option Plan
  | .block [check,ret] => do
    let rejects ← reserved (← HeaderOutcome.reject check)
    let (.cond "int" (.convert .integral "int" flag) scanning executing,result) ←
      HeaderOutcome.decision ret | none
    guard (scan flag && scanCall scanning)
    return ⟨rejects,← execute executing,result⟩
  | _ => none

theorem decoded : (decode PackedArms.arms.bank).isSome = true := by rfl
def plan := (decode PackedArms.arms.bank).get decoded

/-- C tests equality to the reserved value. Equivalence with the
register range test depends on the destination coming from a nibble. -/
theorem allowed {dst n : Nat} (within : dst ≤ n) :
    (!plan.rejects dst n) = true ↔ dst < n := by
  have eq : plan.rejects dst n = (dst == n) := by rfl
  simp only [eq,Bool.not_eq_true',beq_eq_false_iff_ne]
  omega

theorem arguments_eq (kind dst : Nat) : plan.arguments kind dst = (kind,dst) := by rfl

theorem result_eq (ok : Bool) : plan.result ok = if ok then .complete else .invalid := by rfl

end RegScript.CSource.HeaderBank
