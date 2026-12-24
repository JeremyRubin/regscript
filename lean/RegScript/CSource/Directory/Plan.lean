import RegScript.CSource.Batch.Code
import RegScript.CSource.Directory.Start
import RegScript.CSource.Directory.Storage
import RegScript.CSourceDequeControl
import RegScript.CSource.Walk.Outcome

namespace RegScript.CSource.DequeControl

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Driver (Status)
open Walk (compareStatus)

/-- Both locals are byte pointers. Only one stays null when the
workspace supplies the bank storage. -/
inductive FreeSource where
  | owned | storage

private def freeSource (t : Tree) : Option FreeSource := do
  let e ← Clang.expression t
  guard (t.same (e.tree .ullong))
  let .call "void" (.convert .function "void (*)(void *)" (.fn "free" "void (void *)"))
      [.convert .bit "void *" (.load (.var name "uint8_t *"))] := e | none
  match name with
  | "owned" => some .owned
  | "storage" => some .storage
  | _ => none

/-- Decode the entire wrapper. The early return occurs before the
register clear, bank allocation and cursor initialization. -/
structure Plan where
  start : Nat
  storage : Storage
  routineStop : Status → Bool
  routineEarly : Status → Bool
  stop : Status → Bool
  early : Status → Bool
  complete : Status → Bool
  drained : Bool → Bool
  release : FreeSource

private def scanMain : Tree → Bool
  | .node "CallExpr:Outcome" [
      .node "ImplicitCastExpr FunctionToPointerDecay:Outcome (*)(Machine *, RsSpan, _Bool)"
        [.node "DeclRefExpr FunctionDecl walk:Outcome (Machine *, RsSpan, _Bool)" []],
      .node "ImplicitCastExpr LValueToRValue:Machine *" [.node "DeclRefExpr ParmVarDecl m:Machine *" []],
      .node "ImplicitCastExpr LValueToRValue:RsSpan" [.node "DeclRefExpr VarDecl main:RsSpan" []],
      .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node flag []]] =>
    flag == "IntegerLiteral 1:int"
  | _ => false

private def routineStatus : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:Outcome"
      [.node "DeclRefExpr VarDecl routine:Outcome" []] => true
  | _ => false

private def localStatus : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:Outcome" [.node "DeclRefExpr VarDecl status:Outcome" []] => true
  | _ => false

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

private def executeMain : Tree → Bool
  | .node "ImplicitCastExpr IntegralCast:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, RsSpan)"
        [.node "DeclRefExpr FunctionDecl run_deque_main:_Bool (Machine *, RsSpan)" []],
      .node "ImplicitCastExpr LValueToRValue:Machine *" [.node "DeclRefExpr ParmVarDecl m:Machine *" []],
      .node "ImplicitCastExpr LValueToRValue:RsSpan" [.node "DeclRefExpr VarDecl main:RsSpan" []]]] => true
  | _ => false

private def finalTests : List Tree → Option ((Status → Bool) × (Bool → Bool) × FreeSource)
  | [.node "DeclStmt" [.node "VarDecl ok:_Bool" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
        [.node "BinaryOperator &&:int" [done,empty]]]],
     release,
     .node "ReturnStmt" [.node "ImplicitCastExpr LValueToRValue:_Bool"
       [.node "DeclRefExpr VarDecl ok:_Bool" []]]] => do
    guard (executeMain done)
    return (fun status => decide (status = .complete),← exhaustion empty,← freeSource release)
  | _ => none

def decode : Tree → Option Plan
  | .node "FunctionDecl static run_deque_program:_Bool (Machine *, RsSpan)" [
      .node "ParmVarDecl m:Machine *" [], .node "ParmVarDecl program:RsSpan" [],
      .node "CompoundStmt" body] => do
    let (start,tail) ← decodeStart body
    let loop :: .node "DeclStmt" [.node "VarDecl status:Outcome" [scan]] ::
        .node "IfStmt" [stop,.node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
          [early]]] :: rest := tail | none
    let (halt,result) ← routineTests loop
    guard (scanMain scan)
    let storage ← decodeStorage registerCount (rest.take 11)
    let (complete,drained,release) ← finalTests (rest.drop 11)
    return ⟨start,storage,← compareStatus routineStatus halt,← compareStatus routineStatus result,
      ← compareStatus localStatus stop,← compareStatus localStatus early,
      complete,drained,release⟩
  | _ => none

theorem decoded : (decode source).isSome = true := by rfl

theorem resolved : Dispatch.Resolves "run_deque_program" source := BatchCode.row ⟨7,by decide⟩

def plan := resolved.select decode decoded

theorem round_trip :
    decode (RestrictedC.Verifier.Batch.runDequeProgram.tree false) = some plan := by
  rw [← source_eq,plan,resolved.select_ok]

theorem plan_eq : plan = (decode source).get decoded := by
  apply Option.some.inj
  rw [← round_trip,Option.some_get,source_eq]

end RegScript.CSource.DequeControl
