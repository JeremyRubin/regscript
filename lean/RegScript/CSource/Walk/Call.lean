import RegScript.CSource.Walk.Routine
import RegScript.Verifier.Source.Batch
import RegScript.RoutineDepth
import RegScript.CSource.Clang.Equality

namespace RegScript.CSource.RoutineCall
open RestrictedC.Verifier.Batch (importedCallDequeRoutine)
open RoutineDepth (Frames repeatLimit conditionalLimit)
open RoutineLoop (descriptor)
open RestrictedC.Verifier.Batch (callDequeRoutine batchRules importedFrame)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

structure Plan where
  full : Nat → Nat → Bool
  repeats : Nat → Bool
  branches : Nat → Bool
  depth : UInt32 → UInt32 → UInt32
  loops : UInt32 → UInt32 → UInt32
  loop : RoutineLoop.Loop

private def limit : Tree → Option Nat
  | .node "ImplicitCastExpr IntegralCast:unsigned int" [
      .node "DeclRefExpr EnumConstantDecl MAX_REPEAT:int" []] => some repeatLimit
  | .node "ImplicitCastExpr IntegralCast:unsigned int" [
      .node "DeclRefExpr EnumConstantDecl MAX_IF:int" []] => some conditionalLimit
  | _ => none

private def caller (name : String) : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:unsigned int" [.node field [s]] =>
    field == "MemberExpr ->" ++ name ++ ":unsigned int" && Walk.stateArg s
  | _ => false

private def count (name : String) : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:unsigned int" [.node field [
      .node "ImplicitCastExpr LValueToRValue:Deques *" [.node "DeclRefExpr VarDecl d:Deques *" []]]] =>
    field == "MemberExpr ->" ++ name ++ ":unsigned int"
  | _ => false

private def inherited : Tree → Bool
  | .node "BinaryOperator -:unsigned int" [a,b] => caller "depth" a && caller "loops" b
  | _ => false

private def threshold (name : String) (count : Tree → Bool) : Tree → Option (Nat → Bool)
  | .node op [.node "BinaryOperator +:unsigned int" [
      .node "ImplicitCastExpr LValueToRValue:unsigned int" [.node field [d]],x],cap] => do
    guard (field == "MemberExpr ->" ++ name ++ ":const unsigned int" && descriptor .execute d && count x)
    let n ← limit cap
    match op with
    | "BinaryOperator >:int" => return fun v => decide (v > n)
    | "BinaryOperator >=:int" => return fun v => decide (v ≥ n)
    | _ => none
  | _ => none

/-- The return stack is indexed by the number of active calls. The
shared walk state retains all enclosing lexical frames. -/
private def slots : Tree → Option (Nat → Nat → Bool)
  | .node op [active,limit] => do
    guard (count "call_count" active && count "routine_count" limit)
    match op with
    | "BinaryOperator >=:int" => return fun n k => decide (n ≥ k)
    | "BinaryOperator >:int" => return fun n k => decide (n > k)
    | _ => none
  | _ => none

/-- The caller step resumes only once its callee reaches the end at
the saved depth. On the represented input range, inequality amounts
to a strictly larger depth or a strictly smaller byte position. -/
private def resume (frame : Tree) : Option RoutineLoop.Loop := do
  guard (frame.same (batchRules.frame.tree false))
  let .node _ [_,_,.node "CompoundStmt" [_,_,_,.node "DeclStmt" [_],_,_,_,_,.node "WhileStmt" [_,
    .node "CompoundStmt" [.node "IfStmt" [test,_,.node "CompoundStmt" [_,_,check]]]]]] := frame | none
  let .node "BinaryOperator &&:int" [.node "BinaryOperator &&:int" [active,
        .node "BinaryOperator ==:int" [_,_]],.node "BinaryOperator ==:int" [depth,_]] := test | none
  guard (count "call_count" active && RoutineLoop.counter "depth" depth)
  let .node "IfStmt" [.node "BinaryOperator !=:int" [_,_],_] := check | none
  return ⟨fun floor depth pos limit => decide (depth > floor) || decide (pos < limit),
          fun tag => tag != .more⟩

def decode (t : Tree) : Option Plan := do
  guard (t.same (callDequeRoutine.tree false))
  let .node "FunctionDecl static call_deque_routine:_Bool (Machine *, WalkState *, const DequeRoutine *, _Bool)"
    [_,_,_,_,.node "CompoundStmt" [_,check,_,_,_,_,_,_,_,_]] := t | none
  let .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [space,a],b] ←
    DirectoryLoop.reject check | none
  return ⟨← slots space,← threshold "repeats" (caller "loops") a,
    ← threshold "conditionals" inherited b, fun depth _ => depth,fun _ loops => loops,
    ← resume importedFrame⟩

theorem decoded : (decode importedCallDequeRoutine).isSome = true := by rfl

def plan := (decode importedCallDequeRoutine).get decoded

theorem round_trip :
    decode (RestrictedC.Verifier.Batch.callDequeRoutine.tree false) = some plan := by
  rw [← RestrictedC.Verifier.Batch.call_deque_routine_source]
  exact (Option.some_get decoded).symm

theorem available (active count : Nat) :
    plan.full active count = false ↔ active < count := by
  change decide (active ≥ count) = false ↔ _
  simp

theorem saved_depth (loops ifs : Nat) (hl : loops ≤ repeatLimit) (hi : ifs ≤ conditionalLimit) :
    (loops+ifs).toUInt8.toNat = loops+ifs := by
  change loops ≤ 4 at hl
  change ifs ≤ 32 at hi
  exact UInt8.toNat_ofNat_of_lt' (by change loops+ifs < 2^8; omega)

theorem stores (depth loops : UInt32) :
    plan.depth depth loops = depth ∧ plan.loops depth loops = loops := ⟨rfl,rfl⟩

theorem pending_eq (floor depth : Nat) (pos limit : UInt64) :
    plan.loop.pending floor depth pos limit = true ↔ floor < depth ∨ pos < limit := by
  change (decide (depth > floor) || decide (pos < limit)) = true ↔ _
  simp

theorem return_edge (floor depth : Nat) (pos limit : UInt64)
    (floored : floor ≤ depth) (bounded : pos ≤ limit) :
    plan.loop.pending floor depth pos limit = false ↔ pos = limit ∧ depth = floor := by
  rw [← Bool.not_eq_true,pending_eq,UInt64.lt_iff_toNat_lt,← UInt64.toNat_inj]
  rw [UInt64.le_iff_toNat_le] at bounded
  omega

theorem reject_eq (tag : Driver.Status) : plan.loop.reject tag = false ↔ tag = .more := by
  cases tag <;> decide

/-- The interpreter passes an ordinal stack and a separate IF depth.
The C parameters are the total depth and the number of repeat frames. -/
def allows (peak : Frames) (loops ifs : Nat) : Bool :=
  !(plan.repeats (peak.loops + loops) || plan.branches (peak.branches + (ifs + loops - loops)))

theorem allows_eq (peak : Frames) (loops ifs : Nat) :
    allows peak loops ifs = true ↔
      peak.loops + loops ≤ repeatLimit ∧ peak.branches + ifs ≤ conditionalLimit := by
  change (!(decide (peak.loops + loops > repeatLimit) ||
    decide (peak.branches + (ifs + loops - loops) > conditionalLimit))) = true ↔ _
  simp

/-- Evaluate the two sums and the intervening subtraction at C width. -/
def guard32 (p : Plan) (peak : Frames) (depth loops : UInt32) : Bool :=
  !(p.repeats (peak.loops.toUInt32 + loops).toNat ||
    p.branches (peak.branches.toUInt32 + (depth - loops)).toNat)

theorem guard32_eq (peak : Frames) (loops ifs : Nat)
    (hl : loops ≤ 4) (hi : ifs ≤ 32) (pl : peak.loops ≤ 4) (pi : peak.branches ≤ 32) :
    guard32 plan peak (ifs+loops).toUInt32 loops.toUInt32 = allows peak loops ifs := by
  have narrow (x : Nat) (small : x ≤ 64) : x.toUInt32.toNat = x :=
    UInt32.toNat_ofNat_of_lt' (by change x < 2^32; omega)
  have sub : loops.toUInt32 ≤ (ifs+loops).toUInt32 := by
    rw [UInt32.le_iff_toNat_le, narrow _ (by omega), narrow _ (by omega)]
    omega
  unfold guard32 allows
  rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_sub_of_le _ _ sub,
    narrow peak.loops (by omega), narrow loops (by omega), narrow peak.branches (by omega),
    narrow (ifs+loops) (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

end RegScript.CSource.RoutineCall
