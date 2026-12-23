import RegScript.CSource.Clang.Import
import RegScript.Verifier.Source.PackedWalk

namespace RegScript.CSource.PackedArms
open RestrictedC.Verifier (Program Stmt Expr)
open RestrictedC.Verifier.Walk

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

structure Arms where
  call : Stmt
  batch : Stmt
  bankTest : Expr
  bank : Stmt
deriving Lean.ToExpr

/-- Select the control and policy arms in their dispatch order. -/
def extract : Program → Program → Option Arms
  | ⟨"packed_control","Outcome","static ",[⟨"m","Machine *",none,none,false⟩,
      ⟨"s","WalkState *",none,none,false⟩,⟨"header","unsigned int",none,none,false⟩,
      ⟨"scan","_Bool",none,none,false⟩],.block [_,_,call,batch,_,_,_,_,_]⟩,
    ⟨"packed_policy","Outcome","static ",[⟨"m","Machine *",none,none,false⟩,
      ⟨"r","Reader *",none,none,false⟩,⟨"dst","unsigned int",none,none,false⟩,
      ⟨"scan","_Bool",none,none,false⟩],.block [_,_,_,_,.branch bankTest bank .absent,_,_,_]⟩ =>
    some ⟨call,batch,bankTest,bank⟩
  | _,_ => none

def read (ctrl policy : Tree) : Option Arms := do
  extract (← Clang.read ctrl) (← Clang.read policy)

private def parsed : Option Arms := by
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (Lean.toExpr (read importedPackedControl importedPackedPolicy))

def arms := parsed.get (by rfl)

theorem imported : read importedPackedControl importedPackedPolicy = some arms := by rfl

theorem round_trip : read (packedControl.tree false) (packedPolicy.tree false) = some arms := by
  rw [← packed_control_source,← packed_policy_source,imported]

end RegScript.CSource.PackedArms
