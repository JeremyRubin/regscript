import RegScript.CSource.Clang.Import
import RegScript.Verifier.Source.Walk

namespace RegScript.CSource.HeaderArms
open RestrictedC.Verifier (Expr Stmt Program)
open RestrictedC.Verifier.Walk (importedWalkHeader)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

structure Arms where
  readerDecl : Stmt
  fetch : Stmt
  split : Stmt
  early : Stmt
  position : Stmt
  layout : Stmt
  charge : Stmt
  repeatTest : Expr
  repeatBody : Stmt
  policyTest : Expr
  kind : Stmt
  deques : Expr
  marker : Stmt
  batch : Stmt
  call : Stmt
  bankTest : Expr
  bank : Stmt
  site : Stmt
  zero : Stmt
  ifTest : Expr
  branch : Stmt
  policy : Stmt
  base : Stmt

/-- The dispatch and layout projections check the tests and surrounding
statements. Keep all bodies in the same order as the typed branches. -/
def extract : Program → Option Arms
  | ⟨"walk_header","Outcome","static inline ",[⟨"m","Machine *",none,none,false⟩,
        ⟨"program","RsSpan",none,none,false⟩,⟨"scan","_Bool",none,none,false⟩,
        ⟨"layout","Layout *",none,none,false⟩,⟨"s","WalkState *",none,none,false⟩],
      .block [readerDecl,fetch,split,early,position,layout,charge,
        .branch repeatTest repeatBody (.branch policyTest
          (.block [.declare [⟨"kind","uint8_t",none,none,false⟩],kind,
            .branch deques (.block [marker,batch,call,.branch bankTest bank .absent,site]) .absent,
            zero,.branch ifTest branch policy]) base),
        .ret (.convert .integral "Outcome" (.enumVal "COMPLETE"))]⟩ =>
    some {readerDecl,fetch,split,early,position,layout,charge,repeatTest,repeatBody,policyTest,
          kind,deques,marker,batch,call,bankTest,bank,site,zero,ifTest,branch,policy,base}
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
