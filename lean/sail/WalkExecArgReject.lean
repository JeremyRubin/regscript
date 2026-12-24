import WalkExecReplay

/-! Connect a failed first record to the ABI return. The extra
  batch debit can fail before the first operand. A later failure
  can follow several successful copies. -/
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

def RejectedMoves (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc site owner : Nat) :=
  Link.ThroughMoves text domain (fun back =>
    ∃ a, ThroughFree text domain back v caller pc a site owner false) s

theorem RecordResult.reject {post : RAM → Work → UInt32 → Prop}
    (run : RecordResult text domain s v caller pc m site owner work calls b id post)
    (step : ∀ a paid number, (b = 0x5d → work.remaining.toNat ≠ 0) → post a paid number →
      RejectedMoves text domain s v caller pc site owner) :
    RejectedMoves text domain s v caller pc site owner := by
  unfold RecordResult at run
  dsimp only at run
  split at run
  · split at run
    · exact .done ⟨m, run.2⟩
    rename_i funded
    exact step _ _ _ (fun _ => funded) run.2.2
  rename_i direct
  have single : b = 0x5d → work.remaining.toNat ≠ 0 := fun h => (direct h).elim
  split at run
  · exact step _ _ _ single run.2.2
  exact step _ _ _ single run.2

theorem FirstLiteralCall.reject
    (run : FirstLiteralCall text domain s v caller pc m site start owner l program dir addr bytes
      work cost calls peak b id bs first len workspace width rest stream values effects)
    (funded : cost < work.remaining.toNat)
    (failed : recordArgs effects dir.cursorBanks b (values.map Arg.literal)
      (dispatchState (mainState dir stream (work.remaining.toNat-cost))) = none) :
    RejectedMoves text domain s v caller pc site owner := by
  obtain ⟨_, _, _, _, _, _, result⟩ := run
  rw [if_neg (fun h => h.2 rfl)] at result
  apply RecordResult.reject result
  intro a paid number room moves
  have balance := dispatchState.balance (mainState.balance (dir := dir) (stream := stream)
    (Nat.le_of_lt funded)) (bodyCost.funded funded)
  rw [recordArgs, if_neg (fun h => room h.1 (balance.symm.trans h.2))] at failed
  rw [failed] at moves
  exact moves.map fun _ ⟨_, _, out⟩ => ⟨_, out⟩

def RejectedCall (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site workspace slots width : Nat) (program : Bytes)
    (dir : ReleaseControl.Directory) (addr : Nat) (bytes : List Nat) :=
  AfterStorage text domain s caller pc m site workspace slots width dir
    (fun p => FreshRegisters v p (storageBytes dir) (caller 11) program.length addr bytes.length
      workspace slots width)
    (fun back _ owner _ => Link.ThroughFills text domain
      (fun state => RejectedMoves text domain state v caller pc site owner) back)

theorem FirstCallPaths.reject
    (run : FirstCallPaths text domain s v caller pc m site start workspace slots width l program dir
      addr bytes work cost calls peak b id bs first len rest stream values effects)
    (funded : cost < work.remaining.toNat)
    (failed : recordArgs effects dir.cursorBanks b (values.map Arg.literal)
      (dispatchState (mainState dir stream (work.remaining.toNat-cost))) = none) :
    RejectedCall text domain s v caller pc m site workspace slots width program dir addr bytes := by
  apply AfterStorage.map run
  intro back a owner storage fills
  exact fills.map fun _ result => result.reject funded failed

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
