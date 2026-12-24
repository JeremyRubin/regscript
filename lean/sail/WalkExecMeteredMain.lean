import WalkExecMeteredReplay
import WalkExecMainFinish
import WalkExecSingleReplay

/-! From a scanned main through all visits to deque cleanup.
  The release result and the linked return use the same work
  threshold and require the same exhaustion of the stream. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v w caller : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {site pc addr start owner count reader : Nat}
  {program bs : List UInt8} {work : Work} {calls : UInt32}
  {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
  {x : Prefix} {n len : Nat} {ord : UInt8}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {f : Suspended}
variable {l : Site}
variable {j left pos width parent value : Nat} {b : RAM} {t : Cpu}
  {next : List Saved} {outer : List Nat}
variable {origin : Nat}
variable {cost ticks rest more depth : Nat} {policy take : Nat}
  {p q : RAM → Work → UInt32 → Prop}
variable {dir : ReleaseControl.Directory} {stream : List UInt8}
  {workspace slots storage length fee : Nat}

def meteredState (dir : ReleaseControl.Directory) (stream : List UInt8)
    (work : Work) (fee cost ticks : Nat) :=
  {mainState dir stream (work.remaining.toNat-fee-cost) with dispatched := ticks}

theorem preflightDecision.metered {answers : Tests}
    (live : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,fee))
    (ops : MeteredRange answers [] 0 dir.main cost ticks) (remaining : length = pos + stream.length)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host)
    (model : MeteredEffects ((services {host with program}).located dir))
    (agrees : MatchesTests answers (mainState dir stream (work.remaining.toNat-fee))) :
    (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
      work.remaining.toNat) =
      if cost ≤ (bodyCost work fee).remaining.toNat ∧ pos = length then
        some (meteredState dir stream work fee cost ticks)
      else none := by
  obtain ⟨_, defs, main, valid, enough, ready, scan⟩ := preflightDecision.complete live
  rw [parsed] at valid
  cases valid
  let e := (services {host with program}).located dir
  unfold ReleaseInterpreter.runWithEffects
  simp only [parsed, bind, Option.bind_some, guard, enough, ↓reduceIte, pure, ready, scan]
  rw [ReleaseReplay.range_eq dir none e _ dir.main.length 0 ⟨0,0⟩ dir.main [] main scan]
  simp only [ReleaseControl.execList, List.reverse_nil, Option.bind_some]
  erw [ops.range model none _ (Nat.le_refl _) ⟨rfl, agrees⟩, meteredCost]
  rw [bodyCost.remaining enough]
  split
  · rename_i funded
    change cost ≤ work.remaining.toNat-fee at funded
    cases stream <;> simp [funded, meteredState, mainState, remaining, failure]
  rename_i short
  change ¬cost ≤ work.remaining.toNat-fee at short
  rw [if_neg (fun h => short h.1)]
  rfl

theorem MeteredRange.finish {track : Prop} {answers : Tests}
    (ops : MeteredRange answers [] 0 dir.main cost ticks)
    (before : AtRange text domain s v caller pc site start owner program dir.routines.length addr
      bytes (mainReader dir) [] [] [] m work calls)
    (parsed : ReleaseDirectory.parse program = some (dir,fee))
    (entry : DequeCaller domain v caller pc)
    (code : ControlCode text bytes addr site start l policy take reader)
    (linked : BranchCode text bytes addr start reader)
    (space : PolicySpace domain v (caller 11) program.length addr bytes.length)
    (reads : RangeInputs text bytes addr policy domain v m track answers)
    (idle : track → Inactive v m []) (stream : StreamCounters v m length pos) :
    ∃ a, ThroughFree text domain s v caller pc a site owner
      (decide (cost ≤ work.remaining.toNat ∧ pos = length)) ∧
      (∀ k, (k < v 2-704 ∨ v 2+22576 ≤ k) →
        (k < v 10 ∨ (v 10+28 ≤ k ∧ k < v 10+36) ∨ v 10+360 ≤ k) → a k = m k) ∧
      (cost ≤ work.remaining.toNat → ExecBudget v a (bodyCost work cost) (calls+ticks.toUInt32)) := by
  have result := ops.execute before code linked entry space
    (by simp) rfl (mainReader.unread parsed) reads idle
  unfold ChargedRun at result
  split at result
  · rename_i funded
    obtain ⟨z, kept, ⟨next, _⟩, _⟩ := result
    obtain ⟨b, budget, _, writes, done⟩ :=
      next.complete code.finish entry rfl rfl (kept.stream entry stream)
    refine ⟨b, by simpa [funded] using done, ?_, fun _ => budget⟩
    intro k stack machine
    exact (writes k (by omega)).trans (kept k (by omega) (by omega) (by omega) (by omega))
  rename_i short
  obtain ⟨b, writes, done⟩ := result
  refine ⟨b, by simpa [short] using done, ?_, fun h => (short h).elim⟩
  intro k stack machine
  exact writes k (by omega) (by omega) (by omega) (by omega)

theorem MainEntry.metered
    (run : MainEntry text domain s v caller pc m site start program addr bytes workspace slots width work)
    (input : DequeInput domain v caller pc m program addr bytes work workspace)
    (arena : ArenaSpace domain v workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length addr bytes.length)
    (decision : preflightDecision program work = .inr dir)
    (base : readLE m 8 (v 10+80) = caller 11) (counters : StreamCounters v m length pos)
    (outer : readLE m 1 (v 10+72) = 0)
    (ops : MeteredRange Tests.immediate [] 0 dir.main cost ticks) (remaining : length = pos + stream.length)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host)
    (model : MeteredEffects ((services {host with program}).located dir))
    (code : ControlCode text bytes addr site start l policy take reader)
    (linked : BranchCode text bytes addr start reader)
    (space : PolicySpace domain v (caller 11) program.length addr bytes.length) :
    ∃ a, LocalWrites v a (arenaReference v caller m program work) ∧
      FinishedPaths text domain s v caller pc a site workspace slots width dir
        (fun p => FreshMain v p (storageBytes dir) (caller 11) program.length addr bytes.length)
        (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
          work.remaining.toNat).isSome := by
  obtain ⟨_, _, _, parsed, _⟩ := preflightDecision.complete decision
  rw [preflightDecision.metered decision parsed ops remaining services host model (MatchesTests.immediate _)]
  rw [apply_ite Option.isSome]
  simp only [Option.isSome_some, Option.isSome_none]
  apply run.finish input arena apart decision parsed base counters
  intro back a owner calls walk stream shared ordinal
  have data : LiveFrames v a (mainReader dir) [] [] :=
    ⟨rfl, ⟨walk.2.driver.depth, shared.loops, trivial, trivial, ordinal.trans outer⟩,
      shared.definition, rfl, by decide, by decide, fun h => False.elim (h rfl)⟩
  obtain ⟨z, done, _⟩ := ops.finish ⟨walk, data⟩ parsed input.toDequeCaller code linked space
    RangeInputs.immediate (fun h => h.elim) stream
  exact ⟨z, done⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
