import RegScript.CSource.Header.Calls

namespace RegScript.CSource.HeaderOrdinary
open HeaderOperand
open Driver (Status)

set_option maxRecDepth 8192

structure Handler where
  scanResult : Status → Status
  arguments : Nat → Nat → Nat × Nat

private def checkScan (name : String) (arg : Tree → Bool) : Tree → Bool
  | .node "CallExpr:Outcome" [
      .node "ImplicitCastExpr FunctionToPointerDecay:Outcome (*)(Reader *, unsigned int)"
        [.node decl []],r,x] =>
    decl == "DeclRefExpr FunctionDecl " ++ name ++ ":Outcome (Reader *, unsigned int)" &&
    Walk.reader r && arg x
  | _ => false

private def handler (name : String) (arg : Tree → Bool) : Tree → Option (Nat → Nat → Nat × Nat)
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, Reader *, unsigned int, unsigned int)"
        [.node decl []],m,r,a,b]] => do
    guard (decl == "DeclRefExpr FunctionDecl " ++ name ++ ":_Bool (Machine *, Reader *, unsigned int, unsigned int)" &&
      DirectoryLoop.machine m && Walk.reader r)
    parameters arg a b
  | _ => none

def decodeBase : Tree → Option Handler
  | .node "IfStmt" [flag,.node "CompoundStmt" [scan],exec] => do
    guard (Walk.scanArg flag)
    let bad ← Walk.compareStatus (checkScan "scan_base" (word "op")) (← reject scan)
    let args ← handler "rs_base_op" (word "op") (← reject exec)
    return ⟨fun status => if bad status then .invalid else .complete,args⟩
  | _ => none

private def localStatus : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:Outcome" [.node "DeclRefExpr VarDecl status:Outcome" []] => true
  | _ => false

private def signature : Tree → Bool
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, Reader *, RsSpan, uint32_t, const uint8_t *)"
        [.node "DeclRefExpr FunctionDecl signature_site:_Bool (Machine *, Reader *, RsSpan, uint32_t, const uint8_t *)" []],
      m,r,program,.node "ImplicitCastExpr LValueToRValue:uint32_t" [.node "DeclRefExpr VarDecl position:uint32_t" []],
      .node "ImplicitCastExpr NoOp:const uint8_t *" [ords]]] =>
    DirectoryLoop.machine m && Walk.reader r && Walk.program program && ordinals ords
  | _ => false

def decodePolicy (kindRead forbidden arm : Tree) : Option Handler := do
  guard (readFailed "rs_byte" "uint8_t" "kind" (← reject kindRead))
  let .node "BinaryOperator &&:int" [.node "ImplicitCastExpr IntegralCast:int" [isDef],site]
    ← reject forbidden | none
  guard (definition isDef && kindIs "P_SIGSITE" site)
  let .node "IfStmt" [flag,.node "CompoundStmt" [
    .node "DeclStmt" [.node "VarDecl status:Outcome" [call]],
    .node "IfStmt" [cmp,.node "ReturnStmt" [status]]],
    .node "IfStmt" [kind,.node "CompoundStmt" [sig],exec]] := arm | none
  guard (Walk.scanArg flag && checkScan "scan_policy" kindArg call && localStatus status)
  let early ← Walk.compareStatus localStatus cmp
  guard (kindIs "P_SIGSITE" kind && signature (← reject sig))
  let args ← handler "rs_policy_op" kindArg (← reject exec)
  return ⟨fun s => if early s then s else .complete,args⟩

open HeaderArms (arms)

theorem base_decoded : (decodeBase arms.base).isSome = true := by rfl
theorem policy_decoded : (decodePolicy arms.kind arms.site arms.policy).isSome = true := by rfl

def base := (decodeBase arms.base).get base_decoded
def policy := (decodePolicy arms.kind arms.site arms.policy).get policy_decoded

theorem base_args (op dst : Nat) : base.arguments op dst = (op,dst) := by rfl
theorem policy_args (kind dst : Nat) : policy.arguments kind dst = (kind,dst) := by rfl

/-- Only a policy scan can pass a success marker through this part of
the header. A non-complete base scan always invalidates the program. -/
theorem base_result (s : Status) :
    base.scanResult s = if s = .complete then .complete else .invalid := by cases s <;> rfl

theorem policy_result (s : Status) : policy.scanResult s = s := by cases s <;> rfl

end RegScript.CSource.HeaderOrdinary
