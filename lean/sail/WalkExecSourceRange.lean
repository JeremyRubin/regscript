import WalkExecSourceMain
import WalkExecResultMetered
import WalkExecRejectExecute
import WalkExecRejectReplay

/-! Run through completed ranges or a failing condition using
  initial register and bank views, including across nested loops. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

variable {domain : Nat → Prop} {v t caller : Registers} {m a : RAM}
  {pc id storage size used lengths out workspace slots width cost : Nat}
  {b : ReleaseDirectory.Bank} {banks : List ReleaseDirectory.Bank}
  {bank : ReleaseMachine.Bank} {dir : ReleaseControl.Directory} {program : List UInt8}

open SourceOp ReleaseInterpreter
variable {p n count site start addr owner : Nat} {s : Cpu}
  {text bytes : List Nat} {contents : RAM} {zero : Bool} {calls : UInt32}
  {work : CSource.Charge.Work}
variable {ok : Bool} {length pos : Nat}
variable {ticks fee policy take reader : Nat} {l : Site} {stream : List UInt8}

open CSource.Charge

/-- A witness need only reach the first error. -/
inductive SourceRange (answers : Tests) (ids : List Nat)
    (depth : Nat) (bs : List UInt8) : Prop where
  | metered {cost ticks : Nat} : MeteredRange answers ids depth bs cost ticks →
      SourceRange answers ids depth bs
  | rejected : RejectedRange answers ids depth bs → SourceRange answers ids depth bs

theorem preflightDecision.rejected
    (live : preflightDecision program work = .inr dir)
    (ops : RejectedRange (initialTest dir) [] 0 dir.main)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host) (stream : List UInt8)
    (model : MeteredEffects ((services {host with program}).located dir)) :
    (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
      work.remaining.toNat).isSome = false := by
  obtain ⟨_, defs, main, parsed, _, ready, scan⟩ := preflightDecision.complete live
  let e := (services {host with program}).located dir
  rw [preflightDecision.accept live parsed ready scan services host stream]
  rw [ReleaseReplay.range_eq dir none e _ dir.main.length 0 ⟨0,0⟩ dir.main [] main scan]
  simp only [ReleaseControl.execList, List.reverse_nil, Option.bind_some]
  rw [ops.range model none _ (Nat.le_refl _) ⟨rfl, rfl⟩]
  rfl

theorem MainEntry.sources {svc : Option Link.Services} {extra : Nat → Prop}
    (run : MainEntry text domain s v caller pc m site start program addr bytes workspace slots width work)
    (input : DequeInput domain v caller pc m program addr bytes work workspace)
    (space : ArenaSpace domain v workspace slots width) (header : ArenaHeader m workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length addr bytes.length)
    (decision : preflightDecision program work = .inr dir)
    (base : readLE m 8 (v 10+80) = caller 11) (counters : StreamCounters v m length pos)
    (outer : readLE m 1 (v 10+72) = 0) (inactive : readLE m 1 (v 10+73) = 0)
    (gap : workspace+workspaceSize slots width ≤ v 2-writerDepth ∨ v 2+22576 ≤ workspace)
    (endPtr : workspace+(4080+15*width) < 2^64)
    (ops : SourceRange (initialTest dir) [] 0 dir.main)
    (remaining : length = pos + stream.length)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host)
    (model : MeteredEffects ((services {host with program}).located dir))
    (code : ControlCode text bytes addr site start l policy take reader)
    (linked : BranchCode text bytes addr start reader)
    (blocks : VerifyBlocks text bytes addr policy)
    (stack : PolicySpace domain v (caller 11) program.length addr bytes.length) :
    ∃ a, LocalWrites v a (arenaReference v caller m program work) ∧
      ResultPaths svc text domain s v caller pc a site workspace slots width dir
        (fun p => FreshSources domain v p dir (caller 11) program.length addr bytes.length
          workspace slots width ∧
            StreamApart (readLE m 8 (v 10+40)) length p (storageBytes dir) ∧
            (p ≠ 0 → extra p)) m work
        (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
          work.remaining.toNat) := by
  obtain ⟨fee, _, _, parsed, enough, _⟩ := preflightDecision.complete decision
  apply run.finishSources input space header apart decision parsed base counters outer inactive
  intro back a owner lengths storage before regs _ banks live idle hash kept _ _ _ _ _ _ _
  apply Link.ThroughMemory.calls
  apply Link.ThroughMemory.done
  have reads : OperandReads text domain v a (fun _ => []) (initialBanks dir.banks) :=
    OperandReads.sources input.toDequeCaller space gap endPtr regs (banks (RangeWrites.refl v a).store)
  cases ops with
  | metered paid =>
    rw [preflightDecision.metered decision parsed paid remaining services host model
      (.sources (mainState dir stream (work.remaining.toNat-fee)))]
    obtain ⟨z, done, same, receipt⟩ := paid.finish before (mainReader.unread parsed)
      input.toDequeCaller code linked stack
      (RangeInputs.sources input.toDequeCaller blocks reads) (fun _ _ => idle) live
    have preserve : CallerBytes v workspace width owner (storageBytes dir) m z := by
      intro k byte other
      have := byte.machine
      have := byte.stack
      exact (same k (by omega) (by omega)).trans (kept k byte other)
    split
    · rename_i success
      refine ⟨z, by simpa [success] using done, preserve, ?_⟩
      intro st eq
      cases eq
      have := input.top
      have := input.high
      have := input.machine
      exact ResultWords.metered enough success.1 (receipt success.1)
        (fun k lo hi => (same k (by omega) (.inr (.inl ⟨lo, hi⟩))).trans (hash k lo hi))
    rename_i fail
    exact ⟨z, by simpa [fail] using done, preserve, by simp⟩
  | rejected bad =>
    obtain ⟨z, writes, done⟩ := bad.execute before code linked blocks input.toDequeCaller stack (by simp) rfl
      (mainReader.unread parsed) reads (fun _ => idle)
    have fail := preflightDecision.rejected decision bad services host stream model
    refine ⟨z, by rw [fail]; exact done, ?_, fun st eq => by simp [eq] at fail⟩
    intro k byte other
    have := byte.stack
    have := byte.machine
    exact (writes k (by omega) (by omega) (by omega) (by omega)).trans (kept k byte other)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
