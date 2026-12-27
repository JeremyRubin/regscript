import WalkExecControlWrites
import WalkExecReservedRun

/-! Combine frame and receipt updates with the larger scratch
  used by reserved policy instructions. The rest of RAM survives
  every executed control-flow range. -/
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
  {x : BranchPrefix} {n len : Nat} {ord : UInt8}

variable {z : RAM}

def RangeWrites (v : Registers) (a m : RAM) :=
  ∀ k, (k < v 2-writerDepth ∨ v 2 ≤ k) → (k < v 2+10096 ∨ v 2+10556 ≤ k) →
    (k < v 10+16 ∨ v 10+28 ≤ k) → (k < v 10+64 ∨ v 10+66 ≤ k) → a k = m k

theorem RangeWrites.refl (v : Registers) (m : RAM) : RangeWrites v m m :=
  fun _ _ _ _ _ => rfl

theorem RangeWrites.trans (later : RangeWrites v z a) (first : RangeWrites v a m) :
    RangeWrites v z m :=
  fun k sp frames fee ord => (later k sp frames fee ord).trans (first k sp frames fee ord)

theorem ReadStep.range (same : ReadStep v a m) : RangeWrites v a m :=
  fun k sp frames fee _ => same k sp (by omega) fee

theorem ControlWrites.range (same : ControlWrites v a m) : RangeWrites v a m :=
  fun k sp => same k (by omega)

theorem RangeWrites.stream (same : RangeWrites v a m) (entry : DequeCaller domain v caller pc) :
    KeepsStream v a m := by
  have := entry.top
  have := entry.high
  have := entry.machine
  exact fun {_ _} h => h.keep fun k lo hi => same k (by omega) (by omega) (by omega) (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
