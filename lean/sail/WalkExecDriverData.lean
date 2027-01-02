import WalkExecBatchVisit

/-! The driver may overwrite its cursor, call count, register masks
  and batch scratch. The original program, directory count, pool and
  program pointers stay available through any number of returns. -/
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

variable {f : Suspended} {fs : List Suspended}

def DriverWrites (v : Registers) (a m : RAM) :=
  ∀ k, (k < v 2-4016 ∨ v 2 ≤ k) → (k < v 2+10032 ∨ v 2+10036 ≤ k) →
    (k < v 2+10056 ∨ v 2+10060 ≤ k) → (k < v 2+10088 ∨ v 2+10112 ≤ k) → a k = m k

theorem DriverWrites.trans (later : DriverWrites v z a) (early : DriverWrites v a m) :
    DriverWrites v z m :=
  fun k s c r p => (later k s c r p).trans (early k s c r p)

theorem DriverWrites.pop : DriverWrites v (returnRAM v m n origin f) m :=
  fun _ _ c r p => returnRAM.keep c (.inr r) p

theorem VisitWrites.driver (same : VisitWrites v a m) : DriverWrites v a m :=
  fun k s _ _ p => same k s (by omega)

structure DriverData (domain : Nat → Prop) (v : Registers) (m : RAM) (origin : Nat)
    (program : List UInt8) (count : Nat) : Prop where
  bytes : ExecWire domain v m origin program
  programBase : readLE m 8 (v 10+72) = origin
  pool : readLE m 8 (v 10+344) = poolBase v
  directory : Batch.Directory domain m (poolBase v) count

theorem DriverData.keep (data : DriverData domain v m origin program count)
    (entry : DequeCaller domain v caller pc) (same : DriverWrites v a m) :
    DriverData domain v a origin program count := by
  have := data.bytes.outside
  have := entry.top
  have := entry.machine
  have := entry.high
  refine ⟨data.bytes.keep ?_, (read_same _ _ ?_).trans data.programBase,
    (read_same _ _ ?_).trans data.pool, data.directory.fits, data.directory.small,
    (read_same _ _ ?_).trans data.directory.size, data.directory.mapped⟩
  all_goals
    intro k lo hi
    try unfold poolBase at lo hi
    exact same k (by omega) (by omega) (by omega) (by omega)

def Suspended.valid (f : Suspended) (program : List UInt8) :=
  f.pos ≤ f.len ∧ f.first+f.len ≤ program.length

theorem DriverData.source (data : DriverData domain v m origin program count)
    (valid : f.valid program) :
    BatchSource domain v m origin f (program.drop f.first) count := by
  have := data.bytes.small
  have := data.bytes.range
  have := data.bytes.outside
  obtain ⟨pos, length⟩ := valid
  refine ⟨⟨pos, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, data.pool, data.directory⟩
  · rw [List.length_drop]; omega
  · rw [List.length_drop]; omega
  · rw [List.length_drop]; omega
  · rw [List.length_drop]; omega
  · intro k lo hi
    rw [List.length_drop] at hi
    exact data.bytes.mapped k (by omega) (by omega)
  intro i b found
  rw [List.getElem?_drop] at found
  rw [Nat.add_assoc]
  exact data.bytes.bytes _ _ found

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
