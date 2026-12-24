import WalkExecVerifyInstruction
import WalkExecMeteredCost

/-! Compare the dispatch and input charges with release replay for
  one VERIFY. A false or unresolved operand cannot continue. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open ReleaseBatch

variable {program stream bs : Bytes} {work : CSource.Charge.Work}
  {dir : ReleaseControl.Directory} {x : Prefix} {b arg : UInt8}
  {st : ReleaseMachine.State} {depth cost ticks rest more pos fuel : Nat}
  {e : ReleaseControl.Effects ReleaseMachine.State}
  {call : ReleaseControl.Invoke ReleaseMachine.State}
  {answers : UInt8 → Option Nat → Option Bool}

def VerifyEffects (e : ReleaseControl.Effects ReleaseMachine.State) :=
  ∀ ords pos sel st, st.code = [] →
    e.ordinary ords pos 0x52 [sel] st =
      (verifyCost (SourceOp.value st.registers st.banks ords.head? sel)).bind
        (fun n => meteredCost n 0 st)

theorem verifyFrame (dir : ReleaseControl.Directory) (definition : Option Nat)
    (loops : Nat) (sel : UInt8) (bs : Bytes) :
    ReleaseControl.frame dir definition loops 0x52 (sel::bs) = some (.ordinary (.op [sel] bs)) := rfl

theorem MeteredEffects.verify {sel : UInt8} (model : MeteredEffects e)
    (effect : VerifyEffects e) (ords : List Nat) (ifs : Nat) (clean : st.code = []) :
    ReleaseReplay.enter e call ords ifs pos 0x52 st (.ordinary (.op [sel] bs)) =
      (verifyCost (SourceOp.value st.registers st.banks ords.head? sel)).bind
        (fun n => (meteredCost (1+n) 1 st).map .atom) := by
  rw [ReleaseReplay.enter, model.debit, ReleaseMachine.debit]
  split
  · rename_i funded
    simp only [Option.map_some, bind, Option.bind_some, model.dispatch,
      effect ords pos sel {st with remaining := st.remaining-1, dispatched := st.dispatched+1}
        clean, pure]
    cases verifyCost (SourceOp.value st.registers st.banks ords.head? sel) with
    | none => rfl
    | some n =>
      simp only [Option.bind_some, meteredCost,
        show n ≤ st.remaining-1 ↔ 1+n ≤ st.remaining by omega, Nat.sub_sub, Nat.add_zero]
      split <;> rfl
  cases verifyCost (SourceOp.value st.registers st.banks ords.head? sel) with
  | none => rfl
  | some n => simp [meteredCost, show ¬1+n ≤ st.remaining by omega]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
