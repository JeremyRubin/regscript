import WalkExecLiveFrames
import WalkNative

/-! At a range boundary the walker can change frames and ordinals
  without charging a dispatch. Account for spills in all three exits. -/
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

def EndWrites (v : Registers) (a m : RAM) :=
  ∀ k, (k < v 2-4000 ∨ v 2 ≤ k) → (k < v 2+10096 ∨ v 2+10556 ≤ k) →
    (k < v 10+64 ∨ v 10+66 ≤ k) → a k = m k

theorem EndWrites.control (same : EndWrites v a m) : ControlWrites v a m :=
  fun k sp fields _ => same k sp fields

theorem EndWrites.counters (same : EndWrites v a m) (entry : DequeCaller domain v caller pc)
    (budget : ExecBudget v m work calls) : Counters v a work calls := by
  have := entry.top
  have := entry.high
  have := entry.machine
  refine ⟨(read_same _ _ ?_).trans budget.spent, (read_same _ _ ?_).trans budget.balance,
    (read_same _ _ ?_).trans budget.dispatched⟩
  all_goals exact fun k lo hi => same k (by omega) (by omega) (by omega)

theorem EndWrites.save (low : 4000 ≤ v 2) (args : TableArgs domain v w) : EndWrites v (saved w m) m := by
  have := args.sp
  intro k scratch _ _
  apply Spill.untouched_byte
  intro x present
  have := spills x present
  unfold base
  omega

theorem EndWrites.restore (same : EndWrites v a m) (call : ExecCall v w site owner) :
    EndWrites v (restoreRange w n parent pos a) m := by
  have := call.reader
  intro k sp fields ordinal
  dsimp only [restoreRange]
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
    store_outside _ _ _ _ _ (by omega)]
  exact same k sp fields ordinal

theorem EndWrites.leave (low : 4000 ≤ v 2) (args : TableArgs domain v w) (call : ExecCall v w site owner)
    (small : n < 36) :
    EndWrites v (restoreRange w n parent pos (outerState w j value (unloop w n j m))) m := by
  apply EndWrites.restore _ call
  have := call.reader
  have := call.machine
  intro k sp fields ordinal
  dsimp only [outerState, unloop, counted]
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
    store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  exact EndWrites.save low args k sp fields ordinal

theorem EndWrites.rewind (low : 4000 ≤ v 2) (args : TableArgs domain v w) (call : ExecCall v w site owner)
    (small : n < 36) (bound : j < 4) :
    EndWrites v (afterAgain w n left j pos width ord m) m := by
  have := call.reader
  have := call.machine
  intro k sp fields ordinal
  dsimp only [afterAgain, advanced, counted]
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
    store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  exact EndWrites.save low args k sp fields ordinal

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
