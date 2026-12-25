import WalkExecAllPairModel
import ExecPolicyTimelockContext

/-! All four timelocks consume a single selector. On acceptance they
  return the charged state with the operand stream exhausted. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def timelockResult (ctx : VM.Context) (ord : Option Nat) (kind sel : UInt8)
    (st : State) : Option State :=
  (SourceOp.value st.registers st.banks ord sel).bind fun xs =>
  (PolicyNumber.timelockAmount xs).bind fun amount =>
    if PolicyOp.Timelock.allows ctx kind amount then some st else none

structure TimelockEffects (ctx : VM.Context) (effects : ReleaseControl.Effects State) : Prop where
  run : ∀ (ords : List Nat) (pos : Nat) (b kind sel : UInt8) (st : State),
    ReleaseEffectFields.kind b = some kind →
    (kind = 17 ∨ kind = 18 ∨ kind = 28 ∨ kind = 29) → st.code = [] →
    effects.ordinary ords pos b [sel] st = timelockResult ctx ords.head? kind sel st

private theorem check (ctx : VM.Context) (kind : UInt8) (xs : Bytes)
    (which : kind = 17 ∨ kind = 18 ∨ kind = 28 ∨ kind = 29) :
    VM.timelock ctx kind xs = (PolicyNumber.timelockAmount xs).bind fun n =>
      if PolicyOp.Timelock.allows ctx kind n then some () else none := by
  unfold VM.timelock
  cases PolicyNumber.timelockAmount xs with
  | none => rfl
  | some n =>
    rcases which with rfl | rfl | rfl | rfl <;>
      simp [PolicyOp.Timelock.allows, guard, bind, pure, failure]
    all_goals
      by_cases enabled : 2 ≤ (ctx.version % 4294967296).toNat ∧ ctx.sequence.toNat < 2147483648 <;>
        simp [enabled]

theorem TimelockEffects.store (ctx : VM.Context) (ord : Option Nat)
    (kind sel : UInt8) (st : State) (clean : st.code = [])
    (which : kind = 17 ∨ kind = 18 ∨ kind = 28 ∨ kind = 29) :
    (do
      let (_, u) ← (do
        let xs ← ReleaseWords.operand (ReleaseMachine.effects ord)
        liftM (VM.timelock ctx kind xs) : ReleaseMachine.Op Unit) {st with code := [sel]}
      guard u.code.isEmpty
      return u) = timelockResult ctx ord kind sel st := by
  simp only [timelockResult, bind, StateT.bind, readSelector]
  cases SourceOp.value st.registers st.banks ord sel with
  | none => rfl
  | some xs =>
    simp only [Option.map_some, Option.bind_some, check ctx kind _ which]
    cases PolicyNumber.timelockAmount xs with
    | none => rfl
    | some n =>
      simp only [Option.bind_some]
      cases PolicyOp.Timelock.allows ctx kind n with
      | false => rfl
      | true =>
        have same : {st with code := []} = st := by rw [← clean]
        exact congrArg some same

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
