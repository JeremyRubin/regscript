import RegScript.CSource.Header.Operands
import RegScript.CSource.Walk.Tests
import RegScript.CSource.Clang.Import
import RegScript.Verifier.Source.Walk

namespace RegScript.CSource.HeaderArms
open RestrictedC.Verifier (Stmt Program)
open RestrictedC.Verifier.Walk (importedWalkHeader)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

structure Arms where
  repeatBody : Stmt
  kind : Stmt
  batch : Stmt
  call : Stmt
  bank : Stmt
  site : Stmt
  branch : Stmt
  policy : Stmt
  base : Stmt

/-- The dispatch and layout projections check the tests and surrounding
statements. Keep all bodies in the same order as the typed branches. -/
def extract : Program → Option Arms
  | ⟨"walk_header","Outcome","static inline ",[⟨"m","Machine *",none,none,false⟩,
        ⟨"program","RsSpan",none,none,false⟩,⟨"scan","_Bool",none,none,false⟩,
        ⟨"layout","Layout *",none,none,false⟩,⟨"s","WalkState *",none,none,false⟩],
      .block [_,_,_,_,_,_,_,.branch _ rep
        (.branch _ (.block [_,kind,
          .branch _ (.block [_,batch,call,.branch _ bank .absent,site]) .absent,
          _,.branch _ branch policy]) base),_]⟩ =>
    some ⟨rep,kind,batch,call,bank,site,branch,policy,base⟩
  | _ => none

/-- Reuse the kernel-checked parse across all nine projections. -/
private def body : Option Program := by
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (Lean.toExpr (Clang.read importedWalkHeader))

private theorem parsed : Clang.read importedWalkHeader = body := by rfl

def arms := (body.bind extract).get (by rfl)

theorem round_trip :
    (Clang.read (RestrictedC.Verifier.Walk.walkHeader.tree false)).bind extract = some arms := by
  rw [← RestrictedC.Verifier.Walk.walk_header_source,parsed]
  exact (Option.some_get _).symm

end RegScript.CSource.HeaderArms
