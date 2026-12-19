import RegScript.CSource.Walk.Calls
import RegScript.WalkSource

namespace RegScript.CSource.HeaderDispatch
open RestrictedC.Verifier.Walk (importedWalkHeader)
open DirectoryLoop (machine)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Fields where
  shift : Nat
  mask : Nat
  marker1 : Nat
  marker2 : Nat
  marker3 : Nat
  equalMarker : Nat
  cost : Nat
  firstBank : Nat
  lastBank : Nat

private def number : Tree → Option Nat
  | .node "IntegerLiteral 0:int" [] => some 0
  | .node "IntegerLiteral 1:int" [] => some 1
  | .node "IntegerLiteral 2:int" [] => some 2
  | .node "IntegerLiteral 3:int" [] => some 3
  | .node "IntegerLiteral 4:int" [] => some 4
  | .node "IntegerLiteral 8:int" [] => some 8
  | .node "IntegerLiteral 15:int" [] => some 15
  | .node "IntegerLiteral 16:int" [] => some 16
  | .node "IntegerLiteral 64:int" [] => some 64
  | .node "IntegerLiteral 166:int" [] => some 166
  | .node "IntegerLiteral 207:int" [] => some 207
  | _ => none

private def word (name : String) : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:unsigned int" [.node decl []] =>
    decl == "DeclRefExpr VarDecl " ++ name ++ ":unsigned int"
  | _ => false

private def byte (name : String) : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:uint8_t" [.node decl []] =>
    decl == "DeclRefExpr VarDecl " ++ name ++ ":uint8_t"
  | _ => false

private def parts : Tree → Option (Nat × Nat)
  | .node "DeclStmt" [
      .node "VarDecl op:unsigned int" [.node "ImplicitCastExpr IntegralCast:unsigned int" [
        .node "BinaryOperator >>:int" [.node "ImplicitCastExpr IntegralCast:int" [h],bits]]],
      .node "VarDecl dst:unsigned int" [.node "ImplicitCastExpr IntegralCast:unsigned int" [
        .node "BinaryOperator &:int" [.node "ImplicitCastExpr IntegralCast:int" [k],mask]]]] => do
    guard (byte "header" h && byte "header" k)
    let shift ← number bits
    guard (shift < 32)
    return (shift, ← number mask)
  | _ => none

private def family (name : String) : Tree → Bool
  | .node "BinaryOperator ==:int" [op,.node "ImplicitCastExpr IntegralCast:unsigned int" [.node val []]] =>
    word "op" op && val == "DeclRefExpr EnumConstantDecl " ++ name ++ ":int"
  | _ => false

private def marker : Tree → Option Nat
  | .node "BinaryOperator ==:int" [op,.node "ImplicitCastExpr IntegralCast:unsigned int" [n]] => do
    guard (word "op" op)
    number n
  | _ => none

private def returns (tag : Driver.Status) : Tree → Bool
  | .node "ReturnStmt" [.node "ImplicitCastExpr IntegralCast:Outcome" [x]] =>
    decide (Walk.outcome x = some tag)
  | _ => false

private def early : Tree → Option (Nat × Nat × Nat × Nat)
  | .node "IfStmt" [.node "BinaryOperator ||:int" [
      .node "BinaryOperator ||:int" [
        .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [a,b],c],
        .node "BinaryOperator &&:int" [test,dst]],
      .node "BinaryOperator ==:int" [.node "ImplicitCastExpr IntegralCast:int" [h],n]],ret] => do
    guard (family "OP_REPEAT" test && word "dst" dst && byte "header" h && returns .marker ret)
    return (← marker a,← marker b,← marker c,← number n)
  | _ => none

/-- Scan mode bypasses both operations. Failed debit returns before
the machine's dispatch count can be incremented. -/
private def charge : Tree → Option Nat
  | .node "IfStmt" [.node "UnaryOperator !:int" [scan],.node "CompoundStmt" [
      .node "IfStmt" [.node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
        .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, size_t)"
          [.node "DeclRefExpr FunctionDecl debit:_Bool (Machine *, size_t)" []],
        m,.node "ImplicitCastExpr IntegralCast:size_t" [n]]],ret],
      .node "UnaryOperator ++:uint32_t" [.node "MemberExpr .dispatches:uint32_t"
        [.node "MemberExpr ->result:RsResult" [p]]]]] => do
    guard (Walk.scanArg scan && machine m && returns .invalid ret && machine p)
    number n
  | _ => none

private def predicate (name : String) : Tree → Bool
  | .node "CallExpr:_Bool" [.node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(unsigned int)"
      [.node fn []], .node "ImplicitCastExpr IntegralCast:unsigned int" [kind]] =>
    fn == "DeclRefExpr FunctionDecl " ++ name ++ ":_Bool (unsigned int)" && byte "kind" kind
  | _ => false

private def banks : Tree → Option (Nat × Nat)
  | .node "IfStmt" [.node "ImplicitCastExpr LValueToRValue:Deques *" [.node "MemberExpr ->deques:Deques *" [m]],
      .node "CompoundStmt" [.node "IfStmt" [test,ret],_,_,
        .node "IfStmt" [.node "BinaryOperator &&:int" [
          .node "BinaryOperator >=:int" [.node "ImplicitCastExpr IntegralCast:int" [a],lo],
          .node "BinaryOperator <=:int" [.node "ImplicitCastExpr IntegralCast:int" [b],hi]],_],_]] => do
    guard (machine m && predicate "is_deque_policy_marker" test && returns .marker ret &&
      byte "kind" a && byte "kind" b)
    return (← number lo,← number hi)
  | _ => none

private def policy : Tree → Option (Nat × Nat)
  | .node "IfStmt" [rep,_,.node "IfStmt" [pol,.node "CompoundStmt" [
      .node "DeclStmt" [.node "VarDecl kind:uint8_t" []],_,deques,
      .node "IfStmt" [.node "BinaryOperator &&:int" [dst,.node "ImplicitCastExpr IntegralCast:int" [test]],ret],
      .node "IfStmt" [.node "BinaryOperator ==:int" [.node "ImplicitCastExpr IntegralCast:int" [kind],
        .node "DeclRefExpr EnumConstantDecl P_IF:int" []],_,_]],_]] => do
    guard (family "OP_REPEAT" rep && family "OP_POLICY" pol && word "dst" dst &&
      predicate "requires_zero_destination" test && returns .marker ret && byte "kind" kind)
    banks deques
  | _ => none

/-- Extract the dispatch operands in their control-flow context.
The reader, layout and individual instruction arms have separate models. -/
def decode : Tree → Option Fields
  | .node "FunctionDecl static inline walk_header:Outcome (Machine *, RsSpan, _Bool, Layout *, WalkState *)" [
      .node "ParmVarDecl m:Machine *" [],.node "ParmVarDecl program:RsSpan" [],
      .node "ParmVarDecl scan:_Bool" [],.node "ParmVarDecl layout:Layout *" [],
      .node "ParmVarDecl s:WalkState *" [],
      .node "CompoundStmt" [_,_,split,test,_,_,paid,branch,ret]] => do
    guard (returns .complete ret)
    let (shift,mask) ← parts split
    let (a,b,c,n) ← early test
    let (lo,hi) ← policy branch
    return ⟨shift,mask,a,b,c,n,← charge paid,lo,hi⟩
  | _ => none

theorem decoded : (decode importedWalkHeader).isSome = true := by rfl

def fields := (decode importedWalkHeader).get decoded

theorem round_trip :
    decode (RestrictedC.Verifier.Walk.walkHeader.tree false) = some fields := by
  rw [← RestrictedC.Verifier.Walk.walk_header_source]
  exact (Option.some_get decoded).symm

theorem split_eq (h : UInt8) :
    (h.toNat >>> fields.shift,h.toNat &&& fields.mask) = (h.toNat / 16,h.toNat % 16) := by
  have table : ∀ i : Fin 256,
      (i.val >>> fields.shift,i.val &&& fields.mask) = (i.val / 16,i.val % 16) := by decide +kernel
  exact table ⟨h.toNat,h.toNat_lt⟩

/-- The execution arm increments dispatches only after a successful
debit. The scan arm bypasses this block entirely. -/
def paid (debit : Nat → σ → Option σ) (dispatch : σ → σ) (s : σ) : Option σ := do
  let t ← debit fields.cost s
  return dispatch t

theorem paid_eq (debit : Nat → σ → Option σ) (dispatch : σ → σ) (s : σ) :
    paid debit dispatch s = (debit 1 s).map dispatch := by
  have unit : fields.cost = 1 := rfl
  rw [paid,unit]
  cases debit 1 s <;> rfl

end RegScript.CSource.HeaderDispatch
