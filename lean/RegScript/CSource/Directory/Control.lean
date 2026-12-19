import RegScript.CSource.Directory.Start
import RegScript.CSource.Directory.Storage
import RegScript.CSourceDequeControl
import RegScript.WalkControl

namespace RegScript.CSource.DequeControl

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Driver (Status)

/-- Decode the entire wrapper. The early return occurs before the
register clear, cursor reservation and bank allocation. -/
structure Plan where
  start : Nat
  storage : Storage
  stop : Status → Bool
  early : Status → Bool
  complete : Status → Bool
  drained : Bool → Bool

private def outcome : Tree → Option Status
  | .node "DeclRefExpr EnumConstantDecl COMPLETE:int" [] => some .complete
  | .node "DeclRefExpr EnumConstantDecl SUCCESS_MARKER:int" [] => some .marker
  | .node "DeclRefExpr EnumConstantDecl INVALID:int" [] => some .invalid
  | .node "DeclRefExpr EnumConstantDecl WALK_MORE:int" [] => some .more
  | _ => none

private def walk (scan : Bool) : Tree → Bool
  | .node "CallExpr:Outcome" [
      .node "ImplicitCastExpr FunctionToPointerDecay:Outcome (*)(Machine *, RsSpan, _Bool, Layout *)"
        [.node "DeclRefExpr FunctionDecl walk:Outcome (Machine *, RsSpan, _Bool, Layout *)" []],
      .node "ImplicitCastExpr LValueToRValue:Machine *" [.node "DeclRefExpr ParmVarDecl m:Machine *" []],
      .node "ImplicitCastExpr LValueToRValue:RsSpan" [.node "DeclRefExpr VarDecl main:RsSpan" []],
      .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node flag []],
      .node "ImplicitCastExpr NullToPointer:Layout *" [.node "CStyleCastExpr NullToPointer:void *"
        [.node "IntegerLiteral 0:int" []]]] =>
    flag == (if scan then "IntegerLiteral 1:int" else "IntegerLiteral 0:int")
  | _ => false

private def localStatus : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:Outcome" [.node "DeclRefExpr VarDecl status:Outcome" []] => true
  | _ => false

private def compareStatus (operand : Tree → Bool) : Tree → Option (Status → Bool)
  | .node op [.node "ImplicitCastExpr IntegralCast:unsigned int" [x],
              .node "ImplicitCastExpr IntegralCast:unsigned int" [y]] => do
    guard (operand x)
    let target ← outcome y
    match op with
    | "BinaryOperator ==:int" => return fun s => decide (s = target)
    | "BinaryOperator !=:int" => return fun s => decide (s ≠ target)
    | _ => none
  | _ => none

private def stream : Tree → Bool
  | .node "MemberExpr ->stream:Reader" [.node "ImplicitCastExpr LValueToRValue:Machine *"
      [.node "DeclRefExpr ParmVarDecl m:Machine *" []]] => true
  | _ => false

/-- The machine stores the unread suffix. Its emptiness represents
equality of the original stream length and the consumed position. -/
private def exhaustion : Tree → Option (Bool → Bool)
  | .node op [.node "ImplicitCastExpr LValueToRValue:size_t" [.node "MemberExpr .pos:size_t" [a]],
      .node "ImplicitCastExpr LValueToRValue:size_t" [.node "MemberExpr .len:size_t"
        [.node "MemberExpr .bytes:RsSpan" [b]]]] => do
    guard (stream a && stream b)
    match op with
    | "BinaryOperator ==:int" => some id
    | "BinaryOperator !=:int" => some Bool.not
    | _ => none
  | _ => none

private def finalTests : List Tree → Option ((Status → Bool) × (Bool → Bool))
  | [.node "DeclStmt" [.node "VarDecl ok:_Bool" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
        [.node "BinaryOperator &&:int" [done,empty]]]],
     .node "CallExpr:void" [
       .node "ImplicitCastExpr FunctionToPointerDecay:void (*)(void *)"
         [.node "DeclRefExpr FunctionDecl free:void (void *)" []],
       .node "ImplicitCastExpr BitCast:void *" [.node "ImplicitCastExpr LValueToRValue:uint8_t *"
         [.node "DeclRefExpr VarDecl owned:uint8_t *" []]]],
     .node "ReturnStmt" [.node "ImplicitCastExpr LValueToRValue:_Bool"
       [.node "DeclRefExpr VarDecl ok:_Bool" []]]] => do
    return (← compareStatus (walk false) done,← exhaustion empty)
  | _ => none

def decode : Tree → Option Plan
  | .node "FunctionDecl static run_deque_program:_Bool (Machine *, RsSpan)" [
      .node "ParmVarDecl m:Machine *" [], .node "ParmVarDecl program:RsSpan" [],
      .node "CompoundStmt" body] => do
    let (start,tail) ← decodeStart body
    let .node "DeclStmt" [.node "VarDecl status:Outcome" [scan]] ::
        .node "IfStmt" [stop,.node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
          [early]]] :: rest := tail | none
    guard (walk true scan)
    let storage ← decodeStorage registerCount (rest.take 10)
    let (complete,drained) ← finalTests (rest.drop 10)
    return ⟨start,storage,← compareStatus localStatus stop,← compareStatus localStatus early,complete,drained⟩
  | _ => none

theorem decoded : (decode source).isSome = true := by rfl

def plan := (decode source).get decoded

inductive Decision where
  | reject | succeed | execute

def decideScan (p : Plan) (s : Status) : Decision :=
  if p.stop s then (if p.early s then .succeed else .reject) else .execute

theorem scan_eq (s : Status) :
    decideScan plan s = match s with
      | .complete => .execute
      | .marker => .succeed
      | _ => .reject := by cases s <;> rfl

theorem complete_eq (s : Status) : plan.complete s = true ↔ s = .complete := by
  cases s <;> decide

theorem drained_eq (empty : Bool) : plan.drained empty = empty := by rfl

theorem start_eq : plan.start = 0 := by rfl

theorem dimensions : plan.storage.registers = 15 ∧ plan.storage.cursorWidth = 4 :=
  ⟨rfl, rfl⟩

theorem owns_eq : plan.storage.owns = fun arrays overflow => arrays || overflow := by rfl

theorem allocate_eq : plan.storage.allocate = fun arrays =>
    if arrays then Allocation.zero else Allocation.fresh := by rfl

theorem round_trip :
    decode (RestrictedC.Verifier.Batch.runDequeProgram.tree false) = some plan := by
  rw [← source_eq]
  exact (Option.some_get decoded).symm

end RegScript.CSource.DequeControl
