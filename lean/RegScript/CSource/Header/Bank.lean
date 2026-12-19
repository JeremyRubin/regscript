import RegScript.CSource.Header.Calls

namespace RegScript.CSource.HeaderBank
open HeaderOperand

set_option maxRecDepth 8192

structure Plan where
  rejects : Nat → Nat → Bool
  arguments : Nat → Nat → Nat × Nat
  result : Bool → Driver.Status

private def reserved : Tree → Option (Nat → Nat → Bool)
  | .node test [dst,.node "ImplicitCastExpr IntegralCast:unsigned int"
      [.node "DeclRefExpr EnumConstantDecl RS_REGISTERS:int" []]] => do
    guard (word "dst" dst)
    match test with
    | "BinaryOperator ==:int" => return fun d n => d == n
    | "BinaryOperator !=:int" => return fun d n => d != n
    | _ => none
  | _ => none

private def scan : Tree → Bool
  | .node "ImplicitCastExpr IntegralCast:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, unsigned int)"
        [.node "DeclRefExpr FunctionDecl scan_deque_op:_Bool (Reader *, unsigned int)" []],
      r,k]] => Walk.reader r && kindArg k
  | _ => false

private def execute : Tree → Option (Nat → Nat → Nat × Nat)
  | .node "ImplicitCastExpr IntegralCast:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, Reader *, unsigned int, unsigned int)"
        [.node "DeclRefExpr FunctionDecl rs_deque_op:_Bool (Machine *, Reader *, unsigned int, unsigned int)" []],
      m,r,a,b]] => do
    guard (DirectoryLoop.machine m && Walk.reader r)
    parameters kindArg a b
  | _ => none

def decode : Tree → Option Plan
  | .node "CompoundStmt" [check,ret] => do
    let rejects ← reserved (← reject check)
    let (test,result) ← decision ret
    let .node "ConditionalOperator:int" [.node "ImplicitCastExpr IntegralCast:int" [flag],yes,no]
      := test | none
    guard (Walk.scanArg flag && scan yes)
    return ⟨rejects,← execute no,result⟩
  | _ => none

theorem decoded : (decode HeaderArms.arms.bank).isSome = true := by rfl
def plan := (decode HeaderArms.arms.bank).get decoded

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
