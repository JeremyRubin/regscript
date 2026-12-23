import RegScript.CSource.Batch.Code
import RegScript.CSource.Batch.Projection
import RegScript.CSource.Directory.Loop

namespace RegScript.CSource.DequeRoutines
open DirectoryLoop
open BatchDecode (integer integer_eq)
open RestrictedC.Verifier.Batch (importedRanges maxRoutines DirectoryRules)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Plan where
  limit : Nat
  rejectZero : Nat → Bool
  lookback : Nat

private def routineIndex : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:unsigned int"
      [.node "DeclRefExpr VarDecl i:unsigned int" []] => true
  | _ => false

private def pass : Tree → Option (List Tree)
  | .node "ForStmt" [
      .node "DeclStmt" [.node "VarDecl i:unsigned int" [.node "ImplicitCastExpr IntegralCast:unsigned int"
        [.node "IntegerLiteral 0:int" []]]],.node "Empty" [],
      .node "BinaryOperator <:int" [i,.node "ImplicitCastExpr LValueToRValue:unsigned int"
        [.node "DeclRefExpr ParmVarDecl count:unsigned int" []]],
      .node "UnaryOperator ++:unsigned int" [.node "DeclRefExpr VarDecl i:unsigned int" []],
      .node "CompoundStmt" body] => do
    guard (routineIndex i)
    return body
  | _ => none

private def defs : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:DequeRoutine *"
      [.node "DeclRefExpr ParmVarDecl defs:DequeRoutine *" []] => true
  | _ => false

private def entry : Tree → Bool
  | .node "ArraySubscriptExpr:DequeRoutine" [p,i] => defs p && routineIndex i
  | _ => false

private def body : Tree → Bool
  | .node "MemberExpr .body:RsSpan" [d] => entry d
  | _ => false

private def length : Tree → Bool
  | .node "MemberExpr .len:size_t" [b] => body b
  | _ => false

private def zeroTest : Tree → Option (Nat → Bool)
  | .node "BinaryOperator ||:int" [read,.node "BinaryOperator &&:int" [
      .node "UnaryOperator !:int" [i],
      .node "UnaryOperator !:int" [.node "ImplicitCastExpr LValueToRValue:uint32_t"
        [.node "DeclRefExpr VarDecl size:uint32_t" []]]]] => do
    guard (readWord "size" read && routineIndex i)
    return fun j => j == 0
  | _ => none

private def sizePass : List Tree → Option (Nat → Bool)
  | [.node "DeclStmt" [.node "VarDecl size:uint32_t" []],check,
     .node "BinaryOperator =:size_t" [dest,.node "ImplicitCastExpr IntegralCast:size_t"
       [.node "ImplicitCastExpr LValueToRValue:uint32_t" [.node "DeclRefExpr VarDecl size:uint32_t" []]]]] => do
    guard (length dest)
    zeroTest (← reject check)
  | _ => none

private def fresh : Tree → Bool
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, size_t, RsSpan *)"
        [.node "DeclRefExpr FunctionDecl rs_take:_Bool (Reader *, size_t, RsSpan *)" []],r,
      .node "ImplicitCastExpr LValueToRValue:size_t" [n],.node "UnaryOperator &:RsSpan *" [b]]] =>
    reader r && length n && body b
  | _ => false

/-- A zero length copies only the preceding span. Scanning starts after
the caller has checked every range, including any after SUCCESS. -/
private def bodyPass : List Tree → Option Nat
  | [.node "IfStmt" [.node "UnaryOperator !:int" [.node "ImplicitCastExpr LValueToRValue:size_t" [n]],
       .node "BinaryOperator =:RsSpan" [dest,.node "ImplicitCastExpr LValueToRValue:RsSpan" [
         .node "MemberExpr .body:RsSpan" [.node "ArraySubscriptExpr:DequeRoutine" [p,
           .node "BinaryOperator -:unsigned int" [i,
             .node "ImplicitCastExpr IntegralCast:unsigned int" [delta]]]]]],check]] => do
    guard (length n && body dest && defs p && routineIndex i && fresh (← reject check))
    Tree.literal "int" delta
  | _ => none

def decode : Tree → Option Plan
  | .node "FunctionDecl static inline rs_directory_ranges:_Bool (Reader *, DequeRoutine *, unsigned int)" [
      .node "ParmVarDecl r:Reader *" [],.node "ParmVarDecl defs:DequeRoutine *" [],
      .node "ParmVarDecl count:unsigned int" [],.node "CompoundStmt" [
        sizes,bodies,.node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
          [.node "IntegerLiteral 1:int" []]]]] => do
    return ⟨maxRoutines,← sizePass (← pass sizes),← bodyPass (← pass bodies)⟩
  | _ => none

private def extracted (p : DirectoryRules) : Option Plan := do
  let n ← integer p.lookback
  return ⟨maxRoutines, fun j => j == 0, n⟩

/-- Both loops start at zero. Recover the actual subtraction operand
before proving separately that the release uses the preceding entry. -/
theorem decode_definitions (p : DirectoryRules) (zero : p.first = 0) :
    decode (p.ranges.tree false) = some ⟨maxRoutines, fun j => j == 0, p.lookback⟩ := by
  have project : decode (p.ranges.tree false) = extracted p := by
    rcases p with ⟨_,_,_,_,_,_,_,first,_⟩
    dsimp only at zero
    subst first
    check_batch_projection
  rw [project]
  simp [extracted, integer_eq]

theorem decoded : (decode importedRanges).isSome = true := by rfl

theorem resolved : Dispatch.Resolves "rs_directory_ranges" importedRanges := BatchCode.row ⟨6,by decide⟩

def plan := resolved.select decode decoded

theorem round_trip :
    decode (RestrictedC.Verifier.Batch.directory.ranges.tree false) = some plan := by
  rw [← RestrictedC.Verifier.Batch.rs_directory_ranges_source,plan,resolved.select_ok]

end RegScript.CSource.DequeRoutines
