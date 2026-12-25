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

private def fieldDigit : Tree → Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:uint32_t" [.node "DeclRefExpr VarDecl field:uint32_t" []],
    .node "ImplicitCastExpr IntegralCast:uint32_t" [.node "IntegerLiteral 16:int" []] => true
  | _, _ => false

private def zeroTest : Tree → Option (Nat → Bool)
  | .node "BinaryOperator ||:int" [read,.node "BinaryOperator &&:int" [
      .node "UnaryOperator !:int" [i],.node "BinaryOperator <:int" [field,digit]]] => do
    guard (readWord "field" read && routineIndex i && fieldDigit field digit)
    return fun j => j == 0
  | _ => none

theorem first_alias (field : Nat) : field < 16 ↔ field / 16 = 0 := by omega

open RestrictedC.Verifier in
/-- Check the signature stores as well as the length assignment. The
extension has one canonical representation per arity and return set. -/
private def signature : Tree :=
  let slot := Expr.index "DequeRoutine" (.load (.param "defs" "DequeRoutine *")) (.load (.var "i" u))
  let args := Expr.dot "arity" w8 slot
  let byte := fun (name : String) => Expr.var name w8
  let widen := fun (x : Expr) => Expr.convert .integral i (.load x)
  let ext := widen (byte "ext")
  let n := Expr.load (.var "results" i)
  let mask := Expr.load (.var "mask" i)
  let read := fun (name : String) => Expr.unary "!" i (.call b
    (.convert .function "_Bool (*)(Reader *, uint8_t *)" (.fn "rs_byte" "_Bool (Reader *, uint8_t *)"))
    [.load (.param "r" "Reader *"),.unary "&" "uint8_t *" (byte name)])
  let fail := fun (x : Expr) => Stmt.branch x (.ret (.convert .truth b .no)) .absent
  let store := fun (x : Expr) => Stmt.eval
    (.op "=" w16 (.dot "return_mask" w16 slot) (.convert .integral w16 x))
  let full := Stmt.block [
    .declare [.named "lo" w8,.named "hi" w8],
    fail (.op "||" i (read "lo") (read "hi")),
    .declare [.initialized "mask" i (.op "+" i (widen (byte "lo"))
      (.op "*" i (.num 256) (widen (byte "hi"))))],
    fail (.op "||" i (.op ">=" i mask (.num 32768)) (.op "&&" i (.op "!=" i mask (.num 32767))
      (.unary "!" i (.op "&" i mask (.op "+" i mask (.num 1)))))),
    store mask]
  let code := Stmt.block [
    store (.num 0),
    .branch (.op "==" i (widen args) (.num 15)) (.block [
      .declare [.named "ext" w8],
      fail (.op "||" i (read "ext") (.op "<" i ext (.num 15))),
      .eval (.op "=" w8 args (.convert .integral w8 (.op "%" i ext (.num 16)))),
      .declare [.initialized "results" i (.op "/" i ext (.num 16))],
      .branch (.op "<" i n (.num 15))
        (store (.op "-" i (.op "<<" i (.num 1) n) (.num 1))) full]) .absent]
  code.tree .ullong false

private def sizePass : List Tree → Option (Nat → Bool)
  | [.node "DeclStmt" [.node "VarDecl field:uint32_t" []],check,
     .node "BinaryOperator =:size_t" [dest,.node "ImplicitCastExpr IntegralCast:size_t"
       [.node "BinaryOperator /:uint32_t" [x,digit]]],
     .node "BinaryOperator =:uint8_t" [.node "MemberExpr .arity:uint8_t" [row],
       .node "ImplicitCastExpr IntegralCast:uint8_t" [.node "BinaryOperator %:uint32_t" [y,base]]],
     init,ext] => do
    guard (length dest && entry row && fieldDigit x digit && fieldDigit y base &&
      signature.same (.node "CompoundStmt" [init,ext]))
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
