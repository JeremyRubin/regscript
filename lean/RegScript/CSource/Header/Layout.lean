import RegScript.CSource.Walk.Evaluation
import RegScript.Verifier.Source.Walk

namespace RegScript.CSource.HeaderLayout
open Walk (stateArg layoutArg counter position)
open Step (Layout)

set_option maxRecDepth 8192

/-- The site comparison uses the position before the header fetch.
The conditional increment and the saved repeat base use different
points in the sequence of layout stores. -/
structure Plan where
  back : UInt64
  selectOnEqual : Bool
  incrementOnRepeat : Bool
  select : Layout → UInt64
  save : Layout → UInt64

private def fetch : Tree → Bool
  | .node "DeclStmt" [.node "VarDecl header:uint8_t" [.node "ImplicitCastExpr LValueToRValue:uint8_t" [
      .node "ArraySubscriptExpr:const uint8_t" [
        .node "ImplicitCastExpr LValueToRValue:const uint8_t *" [
          .node "MemberExpr .data:const uint8_t *" [.node "MemberExpr ->bytes:RsSpan" [
            .node "ImplicitCastExpr LValueToRValue:Reader *" [.node "DeclRefExpr VarDecl r:Reader *" []]]]],
        .node "UnaryOperator postfix ++:size_t" [p]]]]] => position p
  | _ => false

private def back : Tree → Option UInt64
  | .node "DeclStmt" [.node "VarDecl position:uint32_t" [.node "CStyleCastExpr IntegralCast:uint32_t" [
      .node "BinaryOperator -:size_t" [.node "ImplicitCastExpr LValueToRValue:size_t" [p],
        .node "ImplicitCastExpr IntegralCast:size_t" [n]]]]] => do
    guard (position p)
    return (← Walk.bit n).toNat.toUInt64
  | _ => none

private def value : Tree → Option (Layout → UInt64)
  | .node "ImplicitCastExpr LValueToRValue:uint64_t" [.node name [q]] => do
    guard (layoutArg q)
    match name with
    | "MemberExpr ->next:uint64_t" => return Layout.next
    | "MemberExpr ->result:uint64_t" => return Layout.result
    | _ => none
  | _ => none

private def equal : String → Option Bool
  | "BinaryOperator ==:int" => some true
  | "BinaryOperator !=:int" => some false
  | _ => none

private def repeatTest : Tree → Option Bool
  | .node op [.node "ImplicitCastExpr LValueToRValue:unsigned int" [
      .node "DeclRefExpr VarDecl op:unsigned int" []],.node "ImplicitCastExpr IntegralCast:unsigned int"
        [.node "DeclRefExpr EnumConstantDecl OP_REPEAT:int" []]] => equal op
  | _ => none

private def update : Tree → Option (Bool × Bool × (Layout → UInt64))
  | .node "IfStmt" [layout,.node "CompoundStmt" [
      .node "IfStmt" [.node op [
        .node "ImplicitCastExpr LValueToRValue:uint32_t" [.node "DeclRefExpr VarDecl position:uint32_t" []],
        .node "ImplicitCastExpr LValueToRValue:uint32_t" [.node "MemberExpr ->offset:uint32_t" [a]]],
        .node "BinaryOperator =:uint64_t" [.node "MemberExpr ->result:uint64_t" [b],v]],
      .node "IfStmt" [test,.node "UnaryOperator ++:uint64_t" [.node "MemberExpr ->next:uint64_t" [c]]]]] => do
    guard (layoutArg layout && layoutArg a && layoutArg b && layoutArg c)
    return (← equal op,← repeatTest test,← value v)
  | _ => none

private def save : Tree → Option (Layout → UInt64)
  | .node "IfStmt" [layout,.node "CompoundStmt" [
      .node "BinaryOperator =:uint64_t" [.node "ArraySubscriptExpr:uint64_t" [
        .node "ImplicitCastExpr ArrayToPointerDecay:uint64_t *"
          [.node "MemberExpr ->repeat_start:uint64_t[4]" [a]],i],v],
      .node "BinaryOperator =:uint8_t" [.node "ArraySubscriptExpr:uint8_t" [
        .node "ImplicitCastExpr ArrayToPointerDecay:uint8_t *"
          [.node "MemberExpr ->last_ordinal:uint8_t[4]" [b]],j],
        .node "ImplicitCastExpr LValueToRValue:uint8_t" [.node "DeclRefExpr VarDecl last_ordinal:uint8_t" []]]]] => do
    guard (layoutArg layout && layoutArg a && layoutArg b && counter "loops" i && counter "loops" j)
    value v
  | _ => none

/-- Project the layout path for a successfully parsed header. The
operand decoder and entry helper supply the repeat flag and ordinal.
Both saves precede the increments of the two frame indices. -/
def decode : Tree → Option Plan
  | .node "FunctionDecl static inline walk_header:Outcome (Machine *, RsSpan, _Bool, Layout *, WalkState *)" [
      .node "ParmVarDecl m:Machine *" [],.node "ParmVarDecl program:RsSpan" [],
      .node "ParmVarDecl scan:_Bool" [],.node "ParmVarDecl layout:Layout *" [],
      .node "ParmVarDecl s:WalkState *" [],
      .node "CompoundStmt" [reader,read,_,_,pos,select,_,
        .node "IfStmt" [test,.node "CompoundStmt" [_,_,_,_,stores,
          .node "UnaryOperator ++:unsigned int" [.node "MemberExpr ->depth:unsigned int" [s]],
          .node "UnaryOperator ++:unsigned int" [.node "MemberExpr ->loops:unsigned int" [t]]],_],_]] => do
    let .reader ← Walk.stepAction reader | none
    guard (fetch read && stateArg s && stateArg t)
    guard (← repeatTest test)
    let (same,inc,get) ← update select
    return ⟨← back pos,same,inc,get,← save stores⟩
  | _ => none

def Plan.count (p : Plan) (s : Step.State μ) (loop : Bool) : Layout :=
  let pos := (s.pos + 1 - p.back).toUInt32
  let l := s.layout
  {l with
    result := if (pos == l.offset) == p.selectOnEqual then p.select l else l.result
    next := if loop == p.incrementOnRepeat then l.next + 1 else l.next}

def Plan.record (p : Plan) (l : Layout) (j : Fin 4) (n : UInt8) : Layout :=
  {l with
    start := fun k => if k = j then some (p.save l) else l.start k
    count := fun k => if k = j then some n else l.count k}

open RestrictedC.Verifier.Walk (importedWalkHeader)
set_option maxHeartbeats 1200000

theorem decoded : (decode importedWalkHeader).isSome = true := by rfl

def plan := (decode importedWalkHeader).get decoded

theorem round_trip :
    decode (RestrictedC.Verifier.Walk.walkHeader.tree false) = some plan := by
  rw [← RestrictedC.Verifier.Walk.walk_header_source]
  exact (Option.some_get decoded).symm

theorem count_eq (s : Step.State μ) (loop : Bool) :
    plan.count s loop =
      {s.layout with
        result := if s.pos.toUInt32 = s.layout.offset then s.layout.next else s.layout.result
        next := if loop then s.layout.next else s.layout.next + 1} := by
  have back : plan.back = 1 := rfl
  have select : plan.select = Layout.next := rfl
  have same : plan.selectOnEqual = true := rfl
  have inc : plan.incrementOnRepeat = false := rfl
  cases loop <;> simp [Plan.count,back,select,same,inc]

theorem record_eq (l : Layout) (j : Fin 4) (n : UInt8) :
    plan.record l j n =
      {l with
        start := fun k => if k = j then some l.next else l.start k
        count := fun k => if k = j then some n else l.count k} := by rfl

end RegScript.CSource.HeaderLayout
