import WalkExecResumeMain
import WalkExecArgReject

/-! Compare the return after one call with literal arguments,
  including a failed BATCH charge or a partial list of copies. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge ReleaseBatch

variable {domain : Nat → Prop} {v caller : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {site pc addr workspace slots width cost start owner first len : Nat}
  {program bs rest stream wire : Bytes} {work : Work} {dir : ReleaseControl.Directory}
  {l : Site} {b id arity : UInt8} {calls : UInt32} {peak : RoutineDepth.Frames}
  {effects : ReleaseBatch.Effects ReleaseMachine.State} {values : List Bytes}
  {n j length pos policy take : Nat}

def reservedCallOK (count : Nat) (peak : RoutineDepth.Frames) (n j length pos : Nat)
    (loaded : Option ReleaseMachine.State) : Bool :=
  match loaded with
  | none => false
  | some st => decide (Batch.admitted 0 count ⟨0,0⟩ peak ∧ n+j ≤ st.remaining ∧ pos = length)

theorem FirstLiteralCall.finishReserved
    (run : FirstLiteralCall text domain s v caller pc m site start owner l program dir addr bytes
      work cost calls peak b id bs first wire.length workspace width (recordTail b rest)
      stream values effects)
    (headers : Headers text bytes addr start) (layout : Layout text start l)
    (code : EffectCode text bytes addr start policy)
    (handler : PolicyOp.ReserveCode text bytes addr policy take)
    (driver : DriverCode text site start l)
    (finish : ExecFinish text site start) (debitCode : Debit (loadLinked text 0) start)
    (entry : DequeCaller domain v caller pc)
    (space : PolicySpace domain v (caller 11) program.length addr bytes.length)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (head : dir.main = b::id::bs) (funded : cost < work.remaining.toNat)
    (body : (dir.starts.2.zip dir.routines)[id.toNat]? = some (first,wire))
    (read : readArgs dir.cursorBanks.length arity.toNat bs =
      some (values.map Arg.literal, recordTail b rest))
    (ops : ReservedList wire n) (suffix : ReservedList rest j)
    (counters : StreamCounters v m length pos) :
    MovesResult text domain s v caller pc site owner
      (reservedCallOK dir.routines.length peak n j length pos
        (recordArgs effects dir.cursorBanks b (values.map Arg.literal)
          (dispatchState (mainState dir stream (work.remaining.toNat-cost))))) := by
  obtain ⟨_, _, _, _, _, _, header, result⟩ := run
  rw [if_neg (fun h => h.2 rfl)] at result
  have balance := dispatchState.balance (mainState.balance (dir := dir) (stream := stream)
    (Nat.le_of_lt funded)) (bodyCost.funded funded)
  apply RecordResult.finish result entry
  · intro batch empty
    rw [recordArgs, if_pos ⟨batch, balance.trans empty⟩]
    rfl
  intro a paid number room kept moves
  have enough : ¬ (b = 0x5d ∧
      (dispatchState (mainState dir stream (work.remaining.toNat-cost))).remaining = 0) :=
    fun h => room h.1 (balance.symm.trans h.2)
  rw [recordArgs, if_neg enough]
  apply moves.map
  rintro back ⟨z, _, saved, out⟩
  generalize loadArgs _ _ _ _ _ = answer at out ⊢
  cases answer with
  | none => exact ⟨z, out⟩
  | some final =>
    obtain ⟨_, _, credit, _, _, entered⟩ := out
    have tail : recordTail b rest <:+ dir.main := by
      rw [head]
      exact (args_suffix _ _ _ _ _ read).trans
        ((List.suffix_cons _ _).trans (List.suffix_cons _ _))
    rw [reservedCallOK, credit]
    exact entered.finishReserved headers layout code handler driver finish debitCode entry space
      parsed body ops (mainReader.afterArgs parsed tail) suffix rfl (saved (kept (header counters)))

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
