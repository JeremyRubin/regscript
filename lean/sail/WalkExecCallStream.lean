import WalkExecEnter

/-! The return rows, reader and work counters are disjoint from
  the two machine words used by the final stream check. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v caller : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {site pc addr start owner count first len : Nat}
  {program : List UInt8} {work : Work} {calls : UInt32} {b : UInt8}
  {cur : Suspended} {fs : List Suspended} {l : Site} {live peak : RoutineDepth.Frames}
variable {w t r u : Registers} {a : RAM} {kind : UInt8} {bs : List UInt8}
  {policy take fuel : Nat}
variable {n p size : Nat}

def KeepsStream (v : Registers) (a m : RAM) :=
  ∀ {length pos}, StreamCounters v m length pos → StreamCounters v a length pos

theorem DriverWrites.stream (same : DriverWrites v a m)
    (entry : DequeCaller domain v caller pc) : KeepsStream v a m := by
  have := entry.top
  have := entry.high
  have := entry.machine
  exact fun {_ _} h => h.keep fun k lo hi => same k (by omega) (by omega) (by omega) (by omega)

theorem pushRAM.stream (entry : DequeCaller domain v caller pc)
    (reader : w 11 = v 2+10088) (small : n < 255) :
    KeepsStream v (pushRAM v w m n cur p size) m := by
  have := entry.top
  have := entry.high
  have := entry.machine
  exact fun {_ _} h => h.keep fun k lo hi => pushRAM.spills reader small (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
