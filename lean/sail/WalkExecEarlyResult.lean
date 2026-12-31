import WalkExecResultMetered
import WalkExecDecision

/-! An early success marker returns the starting interpreter state. Its
  only charge is the directory fee, and none of the three activity
  counters change. No workspace length reset precedes this return. -/
namespace RegScript.RV64.SailProof.WalkBatch

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId Verifier

namespace Preflight

open CSource.Charge ReleaseInterpreter

variable {domain : Nat → Prop} {v caller : Registers} {m a : RAM}
  {workspace width k pc : Nat} {program : List UInt8} {work : Work} {ok : Bool}

theorem CallerByte.preflight (live : CallerByte v workspace width k)
    (writes : LocalWrites v a (arenaReference v caller m program work)) :
    a k = m k := by
  have := live.tables
  have same := live.scanned writes
  rw [clearLengths, Link.fillBytes, if_neg (by omega)] at same
  exact same

private theorem markerState (early : preflightDecision program work = .inl ok)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host) (stream : List UInt8) (st : ReleaseMachine.State)
    (success : runWithEffects services Extensions.reader host program stream
      work.remaining.toNat = some st) :
    ∃ dir cost, ReleaseDirectory.parse program = some (dir, cost) ∧ cost ≤ work.remaining.toNat ∧
      st = mainState dir stream (work.remaining.toNat-cost) := by
  unfold runWithEffects at success
  cases parsed : ReleaseDirectory.parse program with
  | none => rw [parsed] at success; contradiction
  | some pair =>
    obtain ⟨dir, cost⟩ := pair
    by_cases enough : cost ≤ work.remaining.toNat
    · refine ⟨dir, cost, rfl, enough, ?_⟩
      rw [parsedDecision parsed, if_neg (by omega), scanDecision, classification] at early
      simp only [parsed, bind, Option.bind_some, guard, enough, ↓reduceIte, pure] at success
      cases defs : ReleaseControl.definitionsUsing Extensions.reader dir with
      | none => rw [defs] at success; contradiction
      | some result =>
        rw [defs] at success early
        cases result with
        | success => exact (Option.some.inj success).symm
        | ready routines =>
          cases body : ReleaseControl.scan dir none dir.main Extensions.reader with
          | invalid => rw [body] at success; contradiction
          | success => rw [body] at success; exact (Option.some.inj success).symm
          | code _ => rw [body] at early; cases early
    simp [parsed, guard, enough, failure] at success

theorem preflightDecision.words (early : preflightDecision program work = .inl ok)
    (entry : DequeCaller domain v caller pc)
    (writes : LocalWrites v a (arenaReference v caller m program work))
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host) (stream : List UInt8) (st : ReleaseMachine.State)
    (success : runWithEffects services Extensions.reader host program stream
      work.remaining.toNat = some st) :
    ResultWords v m work st a := by
  obtain ⟨dir, cost, parsed, enough, rfl⟩ := markerState early services host stream st success
  have := entry.top
  have := entry.high
  have := entry.machine
  have unchanged (n : Nat) (lo : 24 ≤ n) (hi : n ≤ 32) :
      readLE a 4 (v 10+n) = addCounter m (v 10+n) 0 := by
    rw [addCounter.zero]
    apply read_same
    intro k x y
    rw [writes k (by omega), arenaReference, preflightRAM.keep (by omega),
      entry.keepMachine (by omega) (by omega)]
  unfold arenaReference at writes
  rw [preflightRAM.paid parsed enough] at writes
  let paid := receipt v (dequeInstalled v caller m) (bodyCost work cost)
  refine ⟨?_, ?_, unchanged 24 (by decide) (by decide), unchanged 28 (by decide) (by decide),
    unchanged 32 (by decide) (by decide)⟩
  · change _ = (work.spent+(work.remaining.toNat-(work.remaining.toNat-cost)).toUInt32).toNat
    rw [show work.remaining.toNat-(work.remaining.toNat-cost) = cost by omega,
      read_same (other := paid) _ _ (fun k lo hi => writes k (by omega))]
    unfold paid receipt
    rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (UInt32.toNat_lt _)
  change _ = work.remaining.toNat-cost
  rw [← bodyCost.remaining enough, read_same (other := paid) _ _ (fun k lo hi => writes k (by omega))]
  exact read_store _ _ _ _ (UInt32.toNat_lt _)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
