import WalkExecRepeatRead
import WalkExecCallStream

/-! Control-flow steps may edit the range bounds, loop and branch
  frames, ordinals and meter. The suspended calls and the base of
  the active slice stay fixed. -/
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
variable {z : RAM} {f : Suspended} {next : Work} {number : UInt32}

def ControlWrites (v : Registers) (a m : RAM) :=
  ∀ k, (k < v 2-4000 ∨ v 2 ≤ k) → (k < v 2+10096 ∨ v 2+10556 ≤ k) →
    (k < v 10+16 ∨ v 10+28 ≤ k) → (k < v 10+64 ∨ v 10+66 ≤ k) → a k = m k

theorem ControlWrites.trans (later : ControlWrites v z a) (first : ControlWrites v a m) :
    ControlWrites v z m :=
  fun k sp frames fee ord => (later k sp frames fee ord).trans (first k sp frames fee ord)

theorem ControlWrites.stream (same : ControlWrites v a m)
    (entry : DequeCaller domain v caller pc) : KeepsStream v a m := by
  have := entry.top
  have := entry.high
  have := entry.machine
  exact fun {_ _} h => h.keep fun k lo hi => same k (by omega) (by omega) (by omega) (by omega)

theorem ControlWrites.table (same : ControlWrites v a m)
    (entry : DequeCaller domain v caller pc) : TableIntact v a m := by
  have := entry.top
  have := entry.high
  have := entry.machine
  exact fun k h => same k (by omega) (by omega) (by omega) (by omega)

theorem ControlWrites.spills (same : ControlWrites v a m)
    (entry : DequeCaller domain v caller pc) (k : Nat)
    (lo : v 2+22472 ≤ k) (hi : k < v 2+22576) : a k = m k := by
  have := entry.top
  have := entry.high
  have := entry.machine
  exact same k (by omega) (by omega) (by omega) (by omega)

theorem ControlWrites.state (same : ControlWrites v a m)
    (entry : DequeCaller domain v caller pc)
    (state : ExecutionState domain v m (caller 11) program count addr bytes work calls cur fs)
    (counter : Counters v a next number)
    (base : f.first = cur.first) (valid : f.valid program)
    (limit : readLE a 8 (v 2+10096) = f.len)
    (pos : readLE a 8 (v 2+10104) = f.pos)
    (depth : readLE a 4 (v 2+10548) = f.depth) :
    ExecutionState domain v a (caller 11) program count addr bytes next number f fs := by
  have := entry.top
  have := entry.high
  have := entry.machine
  have data := state.driver.data
  have pool : readLE a 8 (v 10+344) = poolBase v :=
    (read_same _ _ (fun k lo hi => same k (by omega) (by omega) (by omega) (by omega))).trans data.pool
  have data' : DriverData domain v a (caller 11) program count := by
    obtain ⟨stack, machine⟩ := state.outside
    refine ⟨data.bytes.keep ?_, (read_same _ _ ?_).trans data.programBase, pool,
      data.directory.fits, data.directory.small,
      (read_same _ _ ?_).trans data.directory.size, data.directory.mapped⟩
    · exact fun k lo hi => same k (by omega) (by omega) (by omega) (by omega)
    · exact fun k lo hi => same k (by omega) (by omega) (by omega) (by omega)
    intro k lo hi
    unfold poolBase at lo hi
    exact same k (by omega) (by omega) (by omega) (by omega)
  have saved : ReturnStack v a fs := by
    have := state.driver.stack.small
    apply state.driver.stack.keep
    · exact fun k lo hi => same k (by omega) (by omega) (by omega) (by omega)
    unfold returnAddress returnBase
    exact fun k lo hi => same k (by omega) (by omega) (by omega) (by omega)
  refine ⟨⟨data', saved, ⟨?_, limit, pos⟩, depth, valid, state.driver.valid⟩,
    ⟨counter.spent, counter.remaining, counter.calls, pool⟩, state.rom.keep ?_, state.outside⟩
  · rw [base]
    exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega)
      (by omega) (by omega))).trans state.driver.current.pointer
  obtain ⟨stack, machine⟩ := state.rom.outside
  exact fun k lo hi => same k (by omega) (by omega) (by omega) (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
