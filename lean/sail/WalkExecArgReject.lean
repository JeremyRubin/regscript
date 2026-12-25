import WalkExecReplay
import WalkExecCallee

/-! Connect a failed first record to the ABI return. The extra
  batch debit can fail before the first operand. A later failure
  can follow several successful copies or the routine push. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge ReleaseBatch

variable {domain : Nat → Prop} {v caller : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {site pc addr workspace slots width cost start owner first len : Nat}
  {program bs rest stream : Bytes} {work : Work} {dir : ReleaseControl.Directory}
  {l : Site} {b id : UInt8} {calls : UInt32} {peak : RoutineDepth.Frames}
  {effects : ReleaseBatch.Effects ReleaseMachine.State} {values : List Bytes}

def MovesResult (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc site owner : Nat) (ok : Bool) :=
  Link.ThroughMoves text domain (fun back =>
    ∃ a, ThroughFree text domain back v caller pc a site owner ok) s

theorem RecordResult.finish {ok : Bool} {post : RAM → Work → UInt32 → Prop}
    (run : RecordResult text domain s v caller pc m site owner work calls b id post)
    (entry : DequeCaller domain v caller pc)
    (failed : b = 0x5d → work.remaining.toNat = 0 → ok = false)
    (step : ∀ a paid number, (b = 0x5d → work.remaining.toNat ≠ 0) → KeepsStream v a m →
      post a paid number →
      MovesResult text domain s v caller pc site owner ok) :
    MovesResult text domain s v caller pc site owner ok := by
  unfold RecordResult at run
  dsimp only at run
  split at run
  · rename_i batch
    split at run
    · rename_i empty
      rw [failed batch empty]
      exact .done ⟨m, run.2⟩
    rename_i funded
    refine step _ _ _ (fun _ => funded) ?_ run.2.2
    exact fun {_ _} h => h.keep fun k lo hi => Batch.update_outside _ _ _ _ k (by omega)
  rename_i direct
  have single : b = 0x5d → work.remaining.toNat ≠ 0 := fun h => (direct h).elim
  split at run
  · exact step _ _ _ single (preserveWrites.stream entry) run.2.2
  exact step _ _ _ single (fun {_ _} h => h) run.2

theorem FirstLiteralCall.reject
    (run : FirstLiteralCall text domain s v caller pc m site start owner l program dir addr bytes
      work cost calls peak b id bs first len workspace width rest stream values effects)
    (funded : cost < work.remaining.toNat)
    (code : ExecFinish text site start) (debitCode : Debit (loadLinked text 0) start)
    (entry : DequeCaller domain v caller pc) (nonempty : 0 < len)
    (exhausted : ∀ final, recordArgs effects dir.cursorBanks b (values.map Arg.literal)
      (dispatchState (mainState dir stream (work.remaining.toNat-cost))) = some final →
      final.remaining = 0) :
    MovesResult text domain s v caller pc site owner false := by
  obtain ⟨_, _, _, _, _, _, _, result⟩ := run
  rw [if_neg (fun h => h.2 rfl)] at result
  apply RecordResult.finish result entry (fun _ _ => rfl)
  intro a paid number room _ moves
  have balance := dispatchState.balance (mainState.balance (dir := dir) (stream := stream)
    (Nat.le_of_lt funded)) (bodyCost.funded funded)
  have paid : ¬ (b = 0x5d ∧
      (dispatchState (mainState dir stream (work.remaining.toNat-cost))).remaining = 0) :=
    fun h => room h.1 (balance.symm.trans h.2)
  simp only [recordArgs, if_neg paid] at exhausted
  apply moves.map
  rintro back ⟨z, _, _, out⟩
  generalize loadArgs _ _ _ _ _ = result at out exhausted
  cases result with
  | none => exact ⟨z, out⟩
  | some final =>
    obtain ⟨_, _, credit, _, _, entered⟩ := out
    exact entered.depleted code debitCode entry nonempty (credit.symm.trans (exhausted _ rfl))

def ReturnedCall (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site workspace slots width : Nat) (program : Bytes)
    (dir : ReleaseControl.Directory) (addr : Nat) (bytes : List Nat) (ok : Bool) :=
  AfterStorage text domain s caller pc m site workspace slots width dir
    (fun p => FreshRegisters v p (storageBytes dir) (caller 11) program.length addr bytes.length
      workspace slots width)
    (fun back _ owner _ => Link.ThroughFills text domain
      (fun state => MovesResult text domain state v caller pc site owner ok) back)

theorem FirstCallPaths.reject
    (run : FirstCallPaths text domain s v caller pc m site start workspace slots width l program dir
      addr bytes work cost calls peak b id bs first len rest stream values effects)
    (funded : cost < work.remaining.toNat)
    (code : ExecFinish text site start) (debitCode : Debit (loadLinked text 0) start)
    (entry : DequeCaller domain v caller pc) (nonempty : 0 < len)
    (exhausted : ∀ final, recordArgs effects dir.cursorBanks b (values.map Arg.literal)
      (dispatchState (mainState dir stream (work.remaining.toNat-cost))) = some final →
      final.remaining = 0) :
    ReturnedCall text domain s v caller pc m site workspace slots width program dir addr bytes false := by
  apply AfterStorage.map run
  intro back a owner storage _ fills
  exact fills.map fun _ result => result.reject funded code debitCode entry nonempty exhausted

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
