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
  charge : Stmt
  sharedRepeat : Nat
  repeatTest : Expr
  repeatBody : Stmt
  policyTest : Expr
  kind : Stmt
  zero : Stmt
  ifTest : Expr
  branch : Stmt
  policy : Stmt
  base : Stmt

/-- The dispatch and control projections check the tests and surrounding
statements. Keep all bodies in the same order as the typed branches. -/
def extract : Program → Option Arms
  | ⟨"walk_header","Outcome","static inline ",[⟨"m","Machine *",none,none,false⟩,
        ⟨"scan","_Bool",none,none,false⟩,
        ⟨"s","WalkState *",none,none,false⟩],
      .block [readerDecl,fetch,split,early,charge,
        .branch (.op "&&" "int" (.load (.arrow "deques" "Deques *" (.load (.param "m" "Machine *"))))
          (.op "!=" "int" (.convert .integral "int" (.load (.var "header" "uint8_t"))) (.num sharedRepeat "int")))
          (.ret (.call "Outcome" (.convert .function "Outcome (*)(Machine *, WalkState *, uint8_t, _Bool)"
            (.fn "packed_instruction" "Outcome (Machine *, WalkState *, uint8_t, _Bool)"))
            [.load (.param "m" "Machine *"),.load (.param "s" "WalkState *"),
             .load (.var "header" "uint8_t"),.load (.param "scan" "_Bool")])) .absent,
        .branch repeatTest repeatBody (.branch policyTest
          (.block [.declare [⟨"kind","uint8_t",none,none,false⟩],kind,
            zero,.branch ifTest branch policy]) base),
        .ret (.convert .integral "Outcome" (.enumVal "COMPLETE"))]⟩ =>
    some {readerDecl,fetch,split,early,charge,sharedRepeat,repeatTest,repeatBody,policyTest,
          kind,zero,ifTest,branch,policy,base}
  | _ => none

/-- Reuse the kernel-checked parse across the dispatch projections. -/
private def body : Option Program := by
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (Lean.toExpr (Clang.read importedWalkHeader))

private theorem parsed : Clang.read importedWalkHeader = body := by rfl

def arms := (body.bind extract).get (by rfl)

/-- Only REPEAT shares the base control path in a packed leaf. -/
theorem shared_repeat : arms.sharedRepeat = 0x50 := by rfl

theorem round_trip :
    (Clang.read (RestrictedC.Verifier.Walk.walkHeader.tree false)).bind extract = some arms := by
  rw [← RestrictedC.Verifier.Walk.walk_header_source,parsed]
  exact (Option.some_get _).symm

end RegScript.CSource.HeaderArms
