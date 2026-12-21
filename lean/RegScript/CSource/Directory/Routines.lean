import RegScript.CSource.Batch.Code
import RegScript.CSource.Batch.Projection
import RegScript.CSource.Directory.Loop

namespace RegScript.CSource.DequeRoutines
open DirectoryLoop
open BatchDecode (integer integer_eq)
open RestrictedC.Verifier.Batch (importedDefinitions maxRoutines DirectoryRules)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Plan where
  limit : Nat
  rejectZero : Nat → Bool
  lookback : Nat

private def defs : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:DequeRoutine *"
      [.node "DeclRefExpr ParmVarDecl defs:DequeRoutine *" []] => true
  | _ => false

private def entry : Tree → Bool
  | .node "ArraySubscriptExpr:DequeRoutine" [p,i] => defs p && index i
  | _ => false

private def body : Tree → Bool
  | .node "MemberExpr .body:RsSpan" [d] => entry d
  | _ => false

private def length : Tree → Bool
  | .node "MemberExpr .len:size_t" [b] => body b
  | _ => false

private def directory : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:Deques *" [.node "MemberExpr ->deques:Deques *" [m]] =>
    machine m
  | _ => false

private def funding : Tree → Option Nat
  | .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [read,
      .node "BinaryOperator >:int" [n,.node "ImplicitCastExpr IntegralCast:uint32_t"
        [.node "DeclRefExpr EnumConstantDecl MAX_ROUTINES:int" []]]],debit] => do
    guard (readWord "count" read && count "uint32_t" n && debitCount "uint32_t" debit)
    return maxRoutines
  | _ => none

private def zeroTest : Tree → Option (Nat → Bool)
  | .node "BinaryOperator ||:int" [read,.node "BinaryOperator &&:int" [
      .node op [i,.node "ImplicitCastExpr IntegralCast:uint32_t" [.node "IntegerLiteral 0:int" []]],
      .node "UnaryOperator !:int" [.node "ImplicitCastExpr LValueToRValue:uint32_t"
        [.node "DeclRefExpr VarDecl size:uint32_t" []]]]] => do
    guard (readWord "size" read && index i)
    match op with
    | "BinaryOperator ==:int" => return fun j => j == 0
    | "BinaryOperator !=:int" => return fun j => j != 0
    | _ => none
  | _ => none

private def sizePass : List Tree → Option (Nat → Bool)
  | [.node "DeclStmt" [.node "VarDecl size:uint32_t" []],check,
     .node "BinaryOperator =:size_t" [dest,.node "ImplicitCastExpr IntegralCast:size_t"
       [.node "ImplicitCastExpr LValueToRValue:uint32_t" [.node "DeclRefExpr VarDecl size:uint32_t" []]]]] => do
    guard (length dest)
    zeroTest (← reject check)
  | _ => none

private def fresh : Tree → Bool
  | .node "BinaryOperator ||:int" [
      .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
        .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, size_t, RsSpan *)"
          [.node "DeclRefExpr FunctionDecl rs_take:_Bool (Reader *, size_t, RsSpan *)" []],r,
        .node "ImplicitCastExpr LValueToRValue:size_t" [n],.node "UnaryOperator &:RsSpan *" [b]]],
      .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
        .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, DequeRoutine *)"
          [.node "DeclRefExpr FunctionDecl scan_deque_routine:_Bool (Machine *, DequeRoutine *)" []],m,
        .node "UnaryOperator &:DequeRoutine *" [d]]]] =>
    reader r && length n && body b && machine m && entry d
  | _ => false

/-- Only a whole-record copy followed by continue can reuse a scan
result. The fresh branch must take and scan the same entry. -/
private def bodyPass : List Tree → Option Nat
  | [.node "IfStmt" [.node "UnaryOperator !:int" [.node "ImplicitCastExpr LValueToRValue:size_t" [n]],
       .node "CompoundStmt" [.node "BinaryOperator =:DequeRoutine" [dest,
         .node "ImplicitCastExpr LValueToRValue:DequeRoutine" [
           .node "ArraySubscriptExpr:DequeRoutine" [p,.node "BinaryOperator -:uint32_t"
             [i,.node "ImplicitCastExpr IntegralCast:uint32_t" [delta]]]]],.node "ContinueStmt" []]],check] => do
    guard (length n && entry dest && defs p && index i && fresh (← reject check))
    Tree.literal "int" delta
  | _ => none

def decode : Tree → Option Plan
  | .node "FunctionDecl static deque_definitions:_Bool (Machine *, Reader *, DequeRoutine *)" [
      .node "ParmVarDecl m:Machine *" [],.node "ParmVarDecl r:Reader *" [],
      .node "ParmVarDecl defs:DequeRoutine *" [],.node "CompoundStmt" [
        .node "DeclStmt" [.node "VarDecl count:uint32_t" []],check,
        .node "BinaryOperator =:const DequeRoutine *" [.node "MemberExpr ->routines:const DequeRoutine *" [d],
          .node "ImplicitCastExpr NoOp:const DequeRoutine *" [p]],
        .node "BinaryOperator =:unsigned int" [.node "MemberExpr ->routine_count:unsigned int" [e],n],
        sizes,bodies,.node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
          [.node "IntegerLiteral 1:int" []]]]] => do
    guard (directory d && defs p && directory e && count "uint32_t" n)
    return ⟨← funding (← reject check),← sizePass (← counted "uint32_t" sizes),
      ← bodyPass (← counted "uint32_t" bodies)⟩
  | _ => none

private def extracted (p : DirectoryRules) : Option Plan := do
  let n ← integer p.lookback
  return ⟨maxRoutines, fun j => j == 0, n⟩

/-- Both loops start at zero. Recover the actual subtraction operand
before proving separately that the release uses the preceding entry. -/
theorem decode_definitions (p : DirectoryRules) (zero : p.first = 0) :
    decode (p.definitions.tree false) = some ⟨maxRoutines, fun j => j == 0, p.lookback⟩ := by
  have project : decode (p.definitions.tree false) = extracted p := by
    rcases p with ⟨_,_,_,_,_,_,_,first,_⟩
    dsimp only at zero
    subst first
    check_batch_projection
  rw [project]
  simp [extracted, integer_eq]

theorem decoded : (decode importedDefinitions).isSome = true := by rfl

theorem resolved : Dispatch.Resolves "deque_definitions" importedDefinitions := BatchCode.row ⟨6,by decide⟩

def plan := resolved.select decode decoded

theorem round_trip :
    decode (RestrictedC.Verifier.Batch.directory.definitions.tree false) = some plan := by
  rw [← RestrictedC.Verifier.Batch.deque_definitions_source,plan,resolved.select_ok]

end RegScript.CSource.DequeRoutines
