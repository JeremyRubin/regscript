import RegScript.CSource.Clang.Inverse
import RegScript.CSource.Walk.Actions
import RegScript.Verifier.Source.Walk

namespace RegScript.CSource.Walk
open RestrictedC.Verifier.Walk (importedWalkStep stepHandler)
open Step (Code)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/- Read the statements in order. A bare conditional action, a block
and an else-if chain have different continuation points. -/
mutual
  def statement : Tree → Option Code
    | .node "IfStmt" [test,.node "CompoundStmt" yes,
        .node "IfStmt" [second,.node "CompoundStmt" other]] => do
      return .elseIf (← stepTest test) (← statements yes)
        (← stepTest second) (← statements other)
    | .node "IfStmt" [test,.node "CompoundStmt" yes] => do
      return .branch (← stepTest test) (← statements yes)
    | .node "IfStmt" [test,action] => do
      return .single (← stepTest test) (← stepAction action)
    | x => Code.act <$> stepAction x
  termination_by structural x => x

  def statements : List Tree → Option Code
    | [] => none
    | head :: rest => do
      let first ← statement head
      if rest.isEmpty then return first
      return .seq first (← statements rest)
  termination_by structural xs => xs
end

def extractStep : Tree → Option Code
  | .node "FunctionDecl static inline walk_step:Outcome (Machine *, RsSpan, _Bool, Layout *, WalkState *)" [
      .node "ParmVarDecl m:Machine *" [],.node "ParmVarDecl program:RsSpan" [],
      .node "ParmVarDecl scan:_Bool" [],.node "ParmVarDecl layout:Layout *" [],
      .node "ParmVarDecl s:WalkState *" [],.node "CompoundStmt" code] => statements code
  | _ => none

def decodeStep := decodeHandler extractStep stepHandler

theorem step_decoded : (decodeStep importedWalkStep).isSome = true := by rfl

def body := (decodeStep importedWalkStep).get step_decoded

theorem body_eq : body = Step.body := by rfl

theorem step_round_trip :
    decodeStep (RestrictedC.Verifier.Walk.walkStep.tree false) = some body := by
  rw [← RestrictedC.Verifier.Walk.walk_step_source]
  exact (Option.some_get step_decoded).symm

end RegScript.CSource.Walk
