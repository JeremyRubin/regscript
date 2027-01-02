import RegScript.CSource.Clang.Import
import RegScript.CSource.Clang.Equality
import RegScript.Verifier.Source.Walk

namespace RegScript.CSource.HeaderArms
open RestrictedC.Verifier (Expr Stmt Program)
open RestrictedC.Verifier.Walk

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

structure Arms where
  split : Stmt
  primary : Expr
  policyKind : Expr
  alu : Expr
  early : Stmt
  charge : Stmt
  sharedRepeat : Nat
  repeatTest : Expr
  repeatBody : Stmt
  policyTest : Expr
  kind : Stmt
  branch : Stmt
  policy : Stmt
  base : Stmt
deriving Lean.ToExpr

/-- The outer walker handles REPEAT. The instruction, control and policy
readers contribute the remaining tests and bodies in dispatch order.
Both early returns must call rs_extension with the original scan flag
before the shared marker tests can run. -/
def extract (header instruction control policy : Option Program) : Option Arms := do
  let p ← header
  let .block [_,_,charge,
        .branch (.op "!=" "int" (.convert .integral "int" (.load (.var "header" "uint8_t"))) (.num sharedRepeat "int"))
          (.ret (.call "Outcome" (.convert .function "Outcome (*)(Machine *, WalkState *, uint8_t, _Bool)"
            (.fn "packed_instruction" "Outcome (Machine *, WalkState *, uint8_t, _Bool)"))
            [.load (.param "m" "Machine *"),.load (.param "s" "WalkState *"),
             .load (.var "header" "uint8_t"),.load (.param "scan" "_Bool")])) .absent,
        decl,check,fee,enter,depth,loops,
        .ret (.convert .integral "Outcome" (.enumVal "COMPLETE"))] := p.body | none
  let inst ← instruction
  let .block [_,split,first,
        .branch alu (.ret (.call "Outcome"
          (.convert .function "Outcome (*)(Machine *, Reader *, unsigned int, _Bool)"
            (.fn "rs_packed_alu" "Outcome (Machine *, Reader *, unsigned int, _Bool)"))
          [.load (.param "m" "Machine *"), .load (.var "r" "Reader *"),
           .load (.var "dst" "unsigned int"), .load (.param "scan" "_Bool")])) .absent,
        early,_,.branch (.op "==" _ _ (.convert .integral _ (.enumVal "OP_SIGHASH")))
          (.ret (.call "Outcome" (.convert .function _ (.fn "packed_unary" _)) _)) .absent,
        .branch repeatTest _ .absent,
        .branch policyTest _ .absent,base,_,_,_] := inst.body | none
  let .branch primary _ .absent := first | none
  guard ((first.tree .ullong false).same (RestrictedC.Verifier.Extended.primary.tree .ullong false))
  let ctrl ← control
  let .block [_,.branch (.op "==" _ (.load (.param "header" _)) (.convert .integral _ (.num 84 _)))
        _ .absent,.branch (.op "==" _ (.load (.param "header" _)) (.convert .integral _ (.num 83 _)))
        branch .absent,_,_,_,_,_,_] := ctrl.body | none
  let pol ← policy
  let .block [_,kind,assigned,_,_,_,_,test,.branch _ _ .absent,exec] := pol.body | none
  let .branch policyKind _ .absent := assigned | none
  guard ((assigned.tree .ullong false).same (RestrictedC.Verifier.Extended.policy.tree .ullong false))
  return ⟨split,primary,policyKind,alu,early,charge,sharedRepeat,repeatTest,.block [decl,check,fee,enter,depth,loops],
          policyTest,kind,branch,.block [test,exec],base⟩

/-- Reuse the kernel-checked parse across the dispatch projections. -/
private def parsed : Option Arms := by
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (Lean.toExpr (extract (Clang.read importedWalkHeader)
      (Clang.read importedPackedInstruction) (Clang.read importedPackedControl)
      (Clang.read importedPackedPolicy)))

def arms := parsed.get (by rfl)

theorem imported : extract (Clang.read importedWalkHeader) (Clang.read importedPackedInstruction)
    (Clang.read importedPackedControl) (Clang.read importedPackedPolicy) = some arms := by rfl

/-- Only REPEAT shares the base control path in a packed leaf. -/
theorem shared_repeat : arms.sharedRepeat = 0x50 := by rfl

theorem round_trip : extract (Clang.read (walkHeader.tree false))
    (Clang.read (packedInstruction.tree false)) (Clang.read (packedControl.tree false))
    (Clang.read (packedPolicy.tree false)) = some arms := by
  rw [← walk_header_source,← packed_instruction_source,← packed_control_source,
    ← packed_policy_source,imported]

end RegScript.CSource.HeaderArms
