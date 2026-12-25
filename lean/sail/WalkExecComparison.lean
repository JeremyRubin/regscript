import WalkExecDecision

/-! Compare all currently closed paths to the interpreter's Boolean.
  The stream models bytes remaining at entry. Early SUCCESS ignores
  them. A complete empty main tests exhaustion. The allocation model
  keeps a separate null-return branch for host resource failure. -/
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

variable {stream : List UInt8} {length pos : Nat}

def ClosedResult (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site workspace slots width : Nat)
    (program : List UInt8) (work : Work) (answer : Bool) :=
  ∃ a, LocalWrites v a (arenaReference v caller m program work) ∧
    match preflightDecision program work with
    | .inl _ => CallerResult text domain s caller pc a answer
    | .inr dir => FinishedPaths text domain s v caller pc a site workspace slots width dir
        (fun p => OutsideDeque v p (storageBytes dir)) answer

theorem MainEntry.compare
    (run : MainEntry text domain s v caller pc m site start program addr bytes workspace slots width work)
    (code : ExecFinish text site start)
    (input : DequeInput domain v caller pc m program addr bytes work workspace)
    (space : ArenaSpace domain v workspace slots width)
    (closed : ∀ dir, preflightDecision program work = .inr dir → dir.main = [])
    (counters : StreamCounters v m length pos) (remaining : length = pos + stream.length)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host) :
    ClosedResult text domain s v caller pc m site workspace slots width program work
      (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host
        program stream work.remaining.toNat).isSome := by
  unfold ClosedResult
  cases decision : preflightDecision program work with
  | inl ok =>
    rw [preflightDecision.returned decision]
    unfold MainEntry at run
    rw [decision] at run
    obtain ⟨_, _, _, changes, hit, same, result⟩ := run
    exact ⟨_, changes, _, _, same, result, hit⟩
  | inr dir =>
    have empty := closed dir decision
    have exhausted : stream.isEmpty = decide (pos = length) := by
      cases stream with
      | nil => simp [remaining]
      | cons b bs =>
        simp only [List.length_cons] at remaining
        simp [show pos ≠ length by omega]
    rw [preflightDecision.empty decision empty, exhausted]
    exact run.empty code input space decision empty counters

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
