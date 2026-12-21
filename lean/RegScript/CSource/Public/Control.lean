import RegScript.CSource.Public.Values

namespace RegScript.CSource.Public
open PooledEntry

/-- The first three arguments are the original workspace, verifier
and witness array. Validate their identities at the call site. Keep
the destination and the caller's result at the instant of the call. -/
structure Call where
  count : Nat
  physical : Nat
  balance : Option UInt32
  destination : Pointer
  output : Option Receipt

/-- The tree describes every possible answer from verify_input.
A stuck evaluation is distinct from returning false. -/
inductive Execution (α : Type) where
  | stuck
  | done (value : α)
  | call (request : Call) (resume : Bool → Receipt → Execution α)

def Execution.bind {α β : Type} (f : α → Execution β) : Execution α → Execution β
  | .stuck => .stuck
  | .done a => f a
  | .call request resume => .call request fun ok r => (resume ok r).bind f

private def invoke (s : Frame) : List Value → Execution (Bool × Frame)
  | [.pointer .workspace, .pointer .verifier, .pointer .items,
      .integer count, .integer physical, .pointer balance, .pointer target] =>
    let ticks := match balance with
      | .null => some none
      | .ticks => s.balance.map some
      | _ => none
    match ticks with
    | none => .stuck
    | some n =>
      .call ⟨count, physical, n, target, s.output⟩ fun ok receipt =>
        if target = .null then .done (ok, s)
        else match assign s target (.record receipt) with
          | none => .stuck
          | some s' => .done (ok, s')
  | _ => .stuck

private def verify := "_Bool (RsWorkspace *, const RsVerifier *, const RsSpan *, size_t, size_t, const uint32_t *, RsResult *)"
private def verifyPtr := "_Bool (*)(RsWorkspace *, const RsVerifier *, const RsSpan *, size_t, size_t, const uint32_t *, RsResult *)"

private def boolean (params : Parameters) (s : Frame) : Tree → Execution (Bool × Frame)
  | .node "CallExpr:_Bool"
      (.node decay [.node callee []] :: args) =>
    if decay == "ImplicitCastExpr FunctionToPointerDecay:" ++ verifyPtr &&
        callee == "DeclRefExpr FunctionDecl verify_input:" ++ verify then
      match operands params s args with
      | some values => invoke s values
      | none => .stuck
    else .stuck
  | x =>
    match (eval params s x).bind Value.truth with
    | none => .stuck
    | some b => .done (b,s)

inductive Flow where
  | next (frame : Frame)
  | returned (ok : Bool) (frame : Frame)

private def store (params : Parameters) (s : Frame) (ptr value : Tree) : Execution Flow :=
  match eval params s ptr, eval params s value with
  | some (.pointer p), some v =>
    match assign s p v with
    | some t => .done (.next t)
    | none => .stuck
  | _, _ => .stuck

private def branch (params : Parameters) (s : Frame) (test : Tree)
    (yes no : Execution Flow) : Execution Flow :=
  match (eval params s test).bind Value.truth with
  | some true => yes
  | some false => no
  | none => .stuck

mutual

def statement (params : Parameters) (s : Frame) : Tree → Execution Flow
  | .node "CompoundStmt" body => statements params s body
  | .node "ReturnStmt" [x] =>
    (boolean params s x).bind fun (ok,t) => .done (.returned ok t)
  | .node "IfStmt" [test,yes] =>
    branch params s test (statement params s yes) (.done (.next s))
  | .node "IfStmt" [test,yes,no] =>
    branch params s test (statement params s yes) (statement params s no)
  | .node "DeclStmt" [.node "VarDecl receipt:RsResult" []] =>
    .done (.next {s with receipt := none})
  | .node "DeclStmt" [.node "VarDecl ok:_Bool" [x]] =>
    (boolean params s x).bind fun (ok,t) => .done (.next {t with ok := some ok})
  | .node "BinaryOperator =:RsResult" [.node "UnaryOperator *:RsResult" [p],x]
  | .node "BinaryOperator =:uint32_t" [.node "UnaryOperator *:uint32_t" [p],x] =>
    store params s p x
  | .node "BinaryOperator =:RsWorkspaceError"
      [.node "MemberExpr ->error:RsWorkspaceError" [p],
       .node "ImplicitCastExpr IntegralCast:RsWorkspaceError"
        [.node "DeclRefExpr EnumConstantDecl RS_WORKSPACE_OK:int" []]] =>
    match eval params s p with
    | some (.pointer .workspace) => .done (.next {s with clearedError := true})
    | _ => .stuck
  | _ => .stuck

def statements (params : Parameters) (s : Frame) : List Tree → Execution Flow
  | [] => .done (.next s)
  | x :: xs => (statement params s x).bind fun
    | .returned ok t => .done (.returned ok t)
    | .next t => statements params t xs

end

structure Exit where
  ok : Bool
  balance : Option UInt32
  output : Option Receipt
  clearedError : Bool

inductive Entry where
  | standalone
  | pooled

/-- Require the ABI positions used by parameter loads. This also
distinguishes the two adjacent size_t arguments of rs_verify_pooled. -/
private def body : Entry → Tree → Option Tree
  | .standalone, .node "FunctionDecl rs_verify:_Bool (RsWorkspace *, const RsVerifier *, const RsSpan *, size_t, RsResult *)"
      [.node "ParmVarDecl w:RsWorkspace *" [], .node "ParmVarDecl v:const RsVerifier *" [],
       .node "ParmVarDecl items:const RsSpan *" [], .node "ParmVarDecl count:size_t" [],
       .node "ParmVarDecl result:RsResult *" [], block] => some block
  | .pooled, .node "FunctionDecl rs_verify_pooled:_Bool (RsWorkspace *, const RsVerifier *, const RsSpan *, size_t, size_t, uint32_t *, RsResult *)"
      [.node "ParmVarDecl w:RsWorkspace *" [], .node "ParmVarDecl v:const RsVerifier *" [],
       .node "ParmVarDecl items:const RsSpan *" [], .node "ParmVarDecl count:size_t" [],
       .node "ParmVarDecl physical_program_bytes:size_t" [], .node "ParmVarDecl remaining_ticks:uint32_t *" [],
       .node "ParmVarDecl result:RsResult *" [], block] => some block
  | _, _ => none

def run (entry : Entry) (source : Tree) (params : Parameters)
    (balance : Option UInt32) (output : Option Receipt) : Execution Exit :=
  match body entry source with
  | none => .stuck
  | some block => (statement params {balance, output} block).bind fun
    | .next _ => .stuck
    | .returned ok t => .done ⟨ok,t.balance,t.output,t.clearedError⟩

end RegScript.CSource.Public
