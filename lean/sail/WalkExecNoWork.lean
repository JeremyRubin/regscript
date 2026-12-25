import WalkExecDepleted
import WalkExecNoDispatch

/-! A nonempty main may start with zero remaining work. Unlike the
  empty case this fetches a byte, so require the new allocation and
  workspace to be disjoint from the program. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {calls : UInt32}

def FreshProgram (v : Registers) (p size origin n : Nat) :=
  OutsideDeque v p size ∧ (origin+n ≤ p ∨ p+size ≤ origin)

theorem MainEntry.depleted
    (run : MainEntry text domain s v caller pc m site start program addr bytes workspace slots width work)
    (code : ExecFinish text site start) (debitCode : Debit (loadLinked text 0) start)
    (input : DequeInput domain v caller pc m program addr bytes work workspace)
    (space : ArenaSpace domain v workspace slots width)
    (separate : AwayFromWorkspace workspace slots width (caller 11) program.length)
    (decision : preflightDecision program work = .inr dir) (nonempty : dir.main ≠ [])
    (cost : ReleaseDirectory.parse program = some (dir, work.remaining.toNat))
    (initial : readLE m 4 (v 10+24) = calls.toNat) :
    ∃ a, LocalWrites v a (arenaReference v caller m program work) ∧
      FinishedPaths text domain s v caller pc a site workspace slots width dir
        (fun p => FreshProgram v p (storageBytes dir) (caller 11) program.length) false := by
  unfold MainEntry at run
  rw [decision] at run
  obtain ⟨a, writes, data, _, paths⟩ := run
  have small := (NanoBase.DirectorySpans.facts cost).cursors
  have offset := (slices cost).last
  have safe : AwayFromWorkspace workspace slots width (caller 11+dir.starts.1) dir.main.length := by
    unfold AwayFromWorkspace at separate ⊢
    omega
  have wire := (data.mainWire cost input.wireSafe).clear space safe
  have paid := data.budget writes input.toDequeCaller cost (Nat.le_refl _) initial
  have budget := paid.keep (fun k lo hi => clearLengths.machine space k lo hi)
  have empty : (bodyCost work work.remaining.toNat).remaining.toNat = 0 := by simp [bodyCost]
  refine ⟨a, writes, paths.finish (fun _ fresh => fresh.1) ?_ ?_⟩
  · intro first
    exact first.depleted code debitCode input.toDequeCaller space small wire safe budget empty nonempty
  intro zero p contents back fresh first
  have := fresh.2
  exact first.depleted code debitCode input.toDequeCaller space small
    (wire.allocate (by omega)) safe (budget.allocate fresh.1) empty nonempty

theorem MainEntry.noWork
    (run : MainEntry text domain s v caller pc m site start program addr bytes workspace slots width work)
    (code : ExecFinish text site start) (debitCode : Debit (loadLinked text 0) start)
    (input : DequeInput domain v caller pc m program addr bytes work workspace)
    (space : ArenaSpace domain v workspace slots width)
    (separate : AwayFromWorkspace workspace slots width (caller 11) program.length)
    (decision : preflightDecision program work = .inr dir) (nonempty : dir.main ≠ [])
    (cost : ReleaseDirectory.parse program = some (dir, work.remaining.toNat))
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (debit : ∀ h (s : ReleaseMachine.State), s.remaining = 0 → (services h).debit 1 s = none)
    (host : ReleaseMachine.Host) (stream : List UInt8) :
    ∃ a, LocalWrites v a (arenaReference v caller m program work) ∧
      FinishedPaths text domain s v caller pc a site workspace slots width dir
        (fun p => FreshProgram v p (storageBytes dir) (caller 11) program.length)
        (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
          work.remaining.toNat).isSome := by
  rw [preflightDecision.depleted decision nonempty cost services debit]
  have small : readLE m 4 (v 10+24) < 2^32 := read_fits _ _ _
  have counter := (UInt32.toNat_ofNat_of_lt' small).symm
  exact run.depleted code debitCode input space separate decision nonempty cost counter

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
