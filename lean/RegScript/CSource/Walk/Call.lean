import RegScript.CSource.Walk.Routine
import RegScript.Verifier.Source.Batch
import RegScript.RoutineDepth

namespace RegScript.CSource.RoutineCall
open RestrictedC.Verifier.Batch (importedCallDequeRoutine)
open RoutineDepth (Frames repeatLimit conditionalLimit)
open RoutineLoop (caller descriptor)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

structure Plan where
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

private def store (name : String) : Tree → Option (UInt32 → UInt32 → UInt32)
  | .node "BinaryOperator =:unsigned int" [.node field [.node "DeclRefExpr VarDecl s:WalkState" []],x] => do
    guard (field == "MemberExpr ." ++ name ++ ":unsigned int")
    if caller "depth" x then return fun depth _ => depth
    else if caller "loops" x then return fun _ loops => loops
    else none
  | _ => none

def decode : Tree → Option Plan
  | .node "FunctionDecl static call_deque_routine:_Bool (Machine *, const DequeRoutine *, unsigned int, unsigned int)" [
      .node "ParmVarDecl m:Machine *" [],.node "ParmVarDecl def:const DequeRoutine *" [],
      .node "ParmVarDecl depth:unsigned int" [],.node "ParmVarDecl loops:unsigned int" [],
      .node "CompoundStmt" [check,.node "DeclStmt" [.node "VarDecl s:WalkState" []],
        start,flag,depth,loops,.node "WhileStmt" [test,.node "CompoundStmt" [step]],
        .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
          [.node "IntegerLiteral 1:int" []]]]] => do
    let .node "BinaryOperator ||:int" [a,b] ← DirectoryLoop.reject check | none
    guard (RoutineLoop.setup .execute start flag)
    return ⟨← threshold "repeats" (caller "loops") a,← threshold "conditionals" inherited b,
      ← store "depth" depth,← store "loops" loops,← RoutineLoop.decode .execute test step⟩
  | _ => none

theorem decoded : (decode importedCallDequeRoutine).isSome = true := by rfl

def plan := (decode importedCallDequeRoutine).get decoded

theorem round_trip :
    decode (RestrictedC.Verifier.Batch.callDequeRoutine.tree false) = some plan := by
  rw [← RestrictedC.Verifier.Batch.call_deque_routine_source]
  exact (Option.some_get decoded).symm

theorem stores (depth loops : UInt32) :
    plan.depth depth loops = depth ∧ plan.loops depth loops = loops := ⟨rfl,rfl⟩

theorem pending_eq (floor depth : Nat) (pos limit : UInt64) :
    plan.loop.pending floor depth pos limit = true ↔ floor < depth ∨ pos < limit := by
  change (decide (depth > floor) || decide (pos < limit)) = true ↔ _
  simp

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
