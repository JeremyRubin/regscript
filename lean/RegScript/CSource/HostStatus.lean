import Lean.Util.CollectAxioms
import RegScript.CSourceFrontend
import RegScript.Verifier.Trees

/-! Check the callback adapters independently of their cryptographic
services. Interpret the failure tests on the actual Clang trees. -/
namespace RegScript.CSource.HostStatus
open RestrictedC.Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem status_codes : cImplicitEnum! "host.c" "RsStatus" =
    ["RS_INVALID", "RS_VALID", "RS_HOST_ERROR"] := rfl

theorem call_fields : cStruct! "host.c" "Call" =
    [("host", "const RsHost *"), ("failed", "_Bool")] := rfl

/-- The wrappers forward the host's user pointer and every argument
in order. A Schnorr verdict is an output argument, separate from the
boolean that reports whether the service completed. -/
private def adapter (name : String) (returnsStatus : Bool) (args : List Binding) : Program :=
  let params := Binding.named "user" "void *" :: args
  let types := "(" ++ String.intercalate ", " (params.map Binding.ty) ++ ")"
  let ty := if returnsStatus then "RsStatus" else b
  let guardName := if returnsStatus then "verdict" else "completed"
  let c := Expr.load (.var "c" "Call *")
  let host := Expr.load (.arrow "host" "const RsHost *" c)
  let user := Expr.convert .unqual "void *" (.arrow "user" "void *const" host)
  let service := Expr.convert .unqual (ty ++ " (*)" ++ types)
    (.arrow name (ty ++ " (*const)" ++ types) host)
  let invoke := Expr.call ty service (user :: args.map (fun arg => .load (.param arg.name arg.ty)))
  let signature := "(Call *, " ++ ty ++ ")"
  let helper := Expr.convert .function (b ++ " (*)" ++ signature)
    (.fn guardName (b ++ " " ++ signature))
  ⟨name,b,"static ",params,.block [
    .declare [.initialized "c" "Call *" (.convert .bit "Call *" (.load (.param "user" "void *")))],
    .ret (.call b helper [c,invoke])]⟩

theorem verdict_adapters :
    cTree! "host.c" "authenticate" [] = (adapter "authenticate" true
      [.named "program" "RsSpan",.named "control" "RsSpan",.named "annex" "RsSpan"]).tree ∧
    cTree! "host.c" "sighash" [] = (adapter "sighash" true
      [.named "flag" w8,.named "site" w32,.named "out" "uint8_t *"]).tree ∧
    cTree! "host.c" "domain" [] = (adapter "domain" true [.named "descriptor" "RsSpan"]).tree :=
  ⟨rfl,rfl,rfl⟩

theorem completion_adapters :
    cTree! "host.c" "digest" [] = (adapter "digest" false
      [.named "parts" "const RsSpan *",.named "count" sz,.named "out" "uint8_t *"]).tree ∧
    cTree! "host.c" "chain" [] = (adapter "chain" false [.named "parts" "const RsSpan *",
      .named "count" sz,.named "state" "RsSpan",.named "start" u,.named "end" u,.named "width" u,
      .named "out" "uint8_t *"]).tree ∧
    cTree! "host.c" "schnorr" [] = (adapter "schnorr" false [.named "curve" "const RsCurve *",
      .named "pk" "RsSpan",.named "sig" "RsSpan",.named "msg" "RsSpan",.named "valid" "_Bool *"]).tree :=
  ⟨rfl,rfl,rfl⟩

def verdict := cTree! "host.c" "verdict" []
def completed := cTree! "host.c" "completed" []

private def code : Tree → Option Nat
  | .node "DeclRefExpr EnumConstantDecl RS_INVALID:int" [] => some 0
  | .node "DeclRefExpr EnumConstantDecl RS_VALID:int" [] => some 1
  | .node "DeclRefExpr EnumConstantDecl RS_HOST_ERROR:int" [] => some 2
  | _ => none

private def predicate (status : Nat) (success : Bool) : Tree → Option Bool
  | .node "BinaryOperator &&:int" [x,y] => do
    return (← predicate status success x) && (← predicate status success y)
  | .node op [.node "ImplicitCastExpr IntegralCast:unsigned int" [
      .node "ImplicitCastExpr LValueToRValue:RsStatus" [
        .node "DeclRefExpr ParmVarDecl status:RsStatus" []]],
      .node "ImplicitCastExpr IntegralCast:unsigned int" [k]] => do
    let target ← code k
    match op with
    | "BinaryOperator ==:int" => return status == target
    | "BinaryOperator !=:int" => return status != target
    | _ => none
  | .node "UnaryOperator !:int" [x] => do return !(← predicate status success x)
  | .node "ImplicitCastExpr IntegralToBoolean:_Bool" [x] => predicate status success x
  | .node "ImplicitCastExpr LValueToRValue:_Bool" [
      .node "DeclRefExpr ParmVarDecl success:_Bool" []] => some success
  | _ => none

/-- Return the kernel's boolean and the updated host failure flag. -/
def step (tree : Tree) (failed : Bool) (status : Nat) (success : Bool) : Option (Bool × Bool) := do
  let .node _ [_,_,.node "CompoundStmt" [
    .node "IfStmt" [test,.node "BinaryOperator =:_Bool" [
      .node "MemberExpr ->failed:_Bool" [.node "ImplicitCastExpr LValueToRValue:Call *" [
        .node "DeclRefExpr ParmVarDecl call:Call *" []]],
      .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "IntegerLiteral 1:int" []]]],
    .node "ReturnStmt" [result]]] := tree | none
  let set ← predicate status success test
  let ok ← predicate status success result
  return (ok, failed || set)

theorem verdict_step (failed : Bool) (status : Nat) :
    step verdict failed status false =
      some (status == 1, failed || (status != 1 && status != 0)) := rfl

theorem completed_step (failed success : Bool) :
    step completed failed 0 success = some (success, failed || !success) := rfl

/-- Check the integer constants in the translation unit that computes
the public surcharge. The reservation proof imports its own copy. -/
elab "hostCostLimits!" : term => do
  let file ← Lean.getFileName
  let names := ["RS_MAX_WITNESS", "RS_BLOCK_COMPUTE_LIMIT", "RS_TICKS_PER_CU"]
  return Lean.toExpr (← names.mapM fun n => clangEnum n file "host.c")

theorem cost_layout :
    hostCostLimits! = [4000000,4000000,4] ∧
    cStruct! "host.c" "RsComputeInput" =
      [("physical_witness_bytes",sz),("program","const RsSpan *")] ∧
    cStruct! "host.c" "RsInputCost" = [("ticks",w32),("extra_weight",w32)] :=
  ⟨rfl,rfl,rfl⟩

/-- Reserve just this input against the block limit. Preserve its ticks
and charge only the allowance in excess of its physical weight. -/
private def inputCost : Program :=
  let physical := Expr.load (.param "physical" sz)
  let program := Expr.param "program" "RsSpan"
  let out := Expr.load (.param "out" "RsInputCost *")
  let status := fun name => Stmt.ret (.convert .integral "RsStatus" (.enumVal name))
  let invalid := status "RS_INVALID"
  let fixed := Expr.num 164 u
  let ticks := Expr.var "ticks" w32
  let base := Expr.load (.var "base" w32)
  let allowance := Expr.load (.var "allowance" w32)
  let extra := Expr.cond w32 (.op ">" i allowance base) (.op "-" w32 allowance base)
    (.convert .integral w32 (.num 0 i))
  let args := "(uint32_t *, const RsComputeInput *, size_t, uint32_t *)"
  let reserve := Expr.convert .function (b ++ " (*)" ++ args)
    (.fn "rs_reserve_transaction" (b ++ " " ++ args))
  ⟨"rs_input_cost","RsStatus","",[
    .named "physical" sz,.named "program" "RsSpan",.named "out" "RsInputCost *"],.block [
    .branch (.op "||" i (.unary "!" i out) (.op "&&" i (.load (.dot "len" sz program))
      (.unary "!" i (.load (.dot "data" "const uint8_t *" program))))) (status "RS_HOST_ERROR") .absent,
    .branch (.op ">" i physical (.convert .integral sz
      (.op "-" u (.convert .integral u (.enumVal "RS_MAX_WITNESS")) fixed))) invalid .absent,
    .declare [.initialized "input" "const RsComputeInput" (.init "RsComputeInput"
      [physical,.convert .noop "const RsSpan *" (.unary "&" "RsSpan *" program)])],
    .declare [.initialized "available" w32 (.convert .integral w32 (.enumVal "RS_BLOCK_COMPUTE_LIMIT")),
      .named "ticks" w32],
    .branch (.unary "!" i (.call b reserve [
      .unary "&" "uint32_t *" (.var "available" w32),
      .unary "&" "const RsComputeInput *" (.var "input" "const RsComputeInput"),
      .convert .integral sz (.num 1 i),.unary "&" "uint32_t *" ticks])) invalid .absent,
    .declare [.initialized "base" w32 (.op "+" u fixed (.cast .integral w32 physical))],
    .declare [.initialized "allowance" w32 (.op "/" w32 (.load ticks)
      (.convert .integral w32 (.enumVal "RS_TICKS_PER_CU")))],
    .eval (.op "=" "RsInputCost" (.unary "*" "RsInputCost" out)
      (.load (.literal "RsInputCost" (.init "RsInputCost" [.load ticks,extra])))),
    status "RS_VALID"]⟩

theorem input_cost_source : cTree! "host.c" "rs_input_cost" [] = inputCost.tree := rfl

def spend := cTree! "host.c" "rs_verify_spend" []

/-- Select the result guards, checking that the flag starts clear and
that the verifier receives the address of that same local object and
the transaction adapter. The
input-cost and page checks before kernel entry have separate contracts. -/
private def exits (tree : Tree) : Option (Tree × Tree × Tree) := do
  let .node _ [_,_,_,_,_,_,.node "CompoundStmt" [_,_,required,_,_,_,_,_,_,_,init,services,
    reader,_,_,_,_,invoke,check,result]] := tree | none
  let .node "BinaryOperator =:_Bool (*)(void *, unsigned int, uint64_t, RsSpan *)" [
    .node "MemberExpr .transaction:_Bool (*)(void *, unsigned int, uint64_t, RsSpan *)" [
      .node "DeclRefExpr VarDecl v:RsVerifier" []],
    .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(void *, unsigned int, uint64_t, RsSpan *)" [
      .node "DeclRefExpr FunctionDecl transaction:_Bool (void *, unsigned int, uint64_t, RsSpan *)" []]]
      := reader | none
  let .node "DeclStmt" [.node "VarDecl call:Call" [.node "InitListExpr:Call" [
    .node "ImplicitCastExpr LValueToRValue:const RsHost *" [
      .node "DeclRefExpr ParmVarDecl host:const RsHost *" []],
    .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "IntegerLiteral 0:int" []]]]] := init | none
  let .node "DeclStmt" [.node "VarDecl v:RsVerifier" [.node "InitListExpr:RsVerifier" (
    .node "ImplicitCastExpr BitCast:void *" [.node "UnaryOperator &:Call *" [
      .node "DeclRefExpr VarDecl call:Call" []]] :: _)]] := services | none
  let .node "DeclStmt" [.node "VarDecl ok:_Bool" [.node "CallExpr:_Bool" [
    .node _ [.node "DeclRefExpr FunctionDecl rs_verify_pooled:_Bool (RsWorkspace *, const RsVerifier *, const RsSpan *, size_t, size_t, uint32_t *, RsResult *)" []],
    .node "ImplicitCastExpr LValueToRValue:RsWorkspace *" [.node "DeclRefExpr ParmVarDecl w:RsWorkspace *" []],
    .node "ImplicitCastExpr NoOp:const RsVerifier *" [.node "UnaryOperator &:RsVerifier *" [
      .node "DeclRefExpr VarDecl v:RsVerifier" []]],_,_,_,_,_]]] := invoke | none
  return (required,check,result)

/-- Missing required services are host failures. CHAIN is optional.
The transaction adapter requests a host reader only on a field access. -/
private def requirements : Stmt :=
  let host := Expr.load (.param "host" "const RsHost *")
  let service := fun name ty args => Expr.convert .unqual (ty ++ " (*)" ++ args)
    (.arrow name (ty ++ " (*const)" ++ args) host)
  let required := [host, .load (.param "items" "const RsSpan *"),
    service "authenticate" "RsStatus" "(void *, RsSpan, RsSpan, RsSpan)",
    service "sighash" "RsStatus" "(void *, uint8_t, uint32_t, uint8_t *)",
    service "digest" b "(void *, const RsSpan *, size_t, uint8_t *)",
    service "domain" "RsStatus" "(void *, RsSpan)",
    service "schnorr" b "(void *, const RsCurve *, RsSpan, RsSpan, RsSpan, _Bool *)"]
  let test := required.foldl (fun acc e => Expr.op "||" i acc (.unary "!" i e))
    (.unary "!" i (.load (.param "w" "RsWorkspace *")))
  .branch test (.ret (.convert .integral "RsStatus" (.enumVal "RS_HOST_ERROR"))) .absent

theorem required_services : (exits spend).map Prod.fst = some (requirements.tree .ullong false) := rfl

theorem workspace_codes : cImplicitEnum! "host.c" "RsWorkspaceError" =
    ["RS_WORKSPACE_OK","RS_WORKSPACE_ALLOCATION","RS_WORKSPACE_BACKEND","RS_WORKSPACE_INTEGRITY"] := rfl

def finish (failed : Bool) (workspace : Nat) (ok : Bool) : Option Nat := do
  let (_,check,result) ← exits spend
  let .node "IfStmt" [.node "BinaryOperator ||:int" [
    .node "ImplicitCastExpr IntegralCast:int" [.node "ImplicitCastExpr LValueToRValue:_Bool" [
      .node "MemberExpr .failed:_Bool" [.node "DeclRefExpr VarDecl call:Call" []]]],
    .node "BinaryOperator !=:int" [.node "ImplicitCastExpr IntegralCast:unsigned int" [
      .node "CallExpr:RsWorkspaceError" [
        .node "ImplicitCastExpr FunctionToPointerDecay:RsWorkspaceError (*)(const RsWorkspace *)" [
          .node "DeclRefExpr FunctionDecl rs_workspace_error:RsWorkspaceError (const RsWorkspace *)" []],
        .node "ImplicitCastExpr NoOp:const RsWorkspace *" [
          .node "ImplicitCastExpr LValueToRValue:RsWorkspace *" [
            .node "DeclRefExpr ParmVarDecl w:RsWorkspace *" []]]]],
      .node "ImplicitCastExpr IntegralCast:unsigned int" [
        .node "DeclRefExpr EnumConstantDecl RS_WORKSPACE_OK:int" []]]],
    .node "ReturnStmt" [.node "ImplicitCastExpr IntegralCast:RsStatus" [failure]]] := check | none
  let .node "ReturnStmt" [.node "ImplicitCastExpr IntegralCast:RsStatus" [
    .node "ConditionalOperator:int" [.node "ImplicitCastExpr IntegralCast:int" [
      .node "ImplicitCastExpr LValueToRValue:_Bool" [.node "DeclRefExpr VarDecl ok:_Bool" []]],
      yes,no]]] := result | none
  let error ← code failure
  let valid ← code yes
  let invalid ← code no
  return if failed || workspace != 0 then error else if ok then valid else invalid

theorem finish_eq (failed : Bool) (workspace : Nat) (ok : Bool) :
    finish failed workspace ok =
      some (if failed || workspace != 0 then 2 else if ok then 1 else 0) := rfl

inductive Reply where
  | status (value : Nat)
  | completion (success : Bool)

def Reply.fault : Reply → Bool
  | .status n => decide (1 < n)
  | .completion success => !success

def record (failed : Bool) : Reply → Option Bool
  | .status n => (step verdict failed n false).map Prod.snd
  | .completion success => (step completed failed 0 success).map Prod.snd

private theorem record_eq (failed : Bool) (r : Reply) :
    record failed r = some (failed || r.fault) := by
  cases r with
  | completion success => rw [record,completed_step]; rfl
  | status n =>
    rw [record,verdict_step]
    have h : (n != 1 && n != 0) = decide (1 < n) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
      omega
    rw [h]
    rfl

private theorem recorded (replies : List Reply) (failed : Bool) :
    replies.foldlM record failed = some (failed || replies.any Reply.fault) := by
  induction replies generalizing failed with
  | nil => simp
  | cons r rest ih =>
    simp only [List.foldlM_cons, record_eq, Option.bind_eq_bind, Option.bind_some,
      ih, List.any_cons, Bool.or_assoc]

/-- For any callback history, an operational error overrides either
kernel verdict and survives all later calls, including cleanup. A
completed negative check alone never produces a host error. -/
theorem classify (replies : List Reply) (workspace : Nat) (ok : Bool) :
    (replies.foldlM record false).bind (fun failed => finish failed workspace ok) =
      some (if (∃ r ∈ replies, r.fault = true) ∨ workspace ≠ 0 then 2 else if ok then 1 else 0) := by
  simp [recorded,finish_eq]

open Lean in
run_cmd do
  for name in [``status_codes,``call_fields,``verdict_adapters,``completion_adapters,``verdict_step,
      ``completed_step,``cost_layout,``input_cost_source,``required_services,``workspace_codes,``finish_eq,``classify] do
    for ax in ← collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end RegScript.CSource.HostStatus
