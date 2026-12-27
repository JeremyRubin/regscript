import WalkExecEntryCode

/-! Recover the main span, machine pool pointer and empty return
  stack from the scan. Register and cursor clears and a fresh
  allocation preserve all four fields. -/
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

structure ExecFields (domain : Nat → Prop) (v : Registers) (m : RAM) (p n : Nat) : Prop where
  frame : Mapped domain 10088 (v 2)
  machine : Mapped domain 8 (v 10+344)
  room : v 10+352 ≤ 2^64
  pointer : readLE m 8 (v 2+8) = p
  length : readLE m 8 (v 2+16) = n
  pool : readLE m 8 (v 10+344) = poolBase v
  calls : readLE m 4 (v 2+10032) = 0

theorem ExecFields.keep (data : ExecFields domain v m p n)
    (span : ∀ k, v 2+8 ≤ k → k < v 2+24 → a k = m k)
    (pool : ∀ k, v 10+344 ≤ k → k < v 10+352 → a k = m k)
    (calls : ∀ k, v 2+10032 ≤ k → k < v 2+10036 → a k = m k) :
    ExecFields domain v a p n :=
  ⟨data.frame, data.machine, data.room,
    (read_same _ _ (fun k lo hi => span k lo (by omega))).trans data.pointer,
    (read_same _ _ (fun k lo hi => span k (by omega) (by omega))).trans data.length,
    (read_same _ _ (fun k lo hi => pool k lo (by omega))).trans data.pool,
    (read_same _ _ (fun k lo hi => calls k lo (by omega))).trans data.calls⟩

theorem RuntimeDirectory.execFields
    (data : RuntimeDirectory domain v m program origin addr bytes dir)
    (space : ArenaSpace domain v workspace slots width) :
    ExecFields domain v (clearLengths m workspace) (origin+dir.starts.1) dir.main.length := by
  have := data.machine.fits
  have before : ExecFields domain v m (origin+dir.starts.1) dir.main.length :=
    ⟨data.stack, data.machine.mapped, by omega, data.pointer, data.length, data.machine.read, data.calls⟩
  exact before.keep (fun k lo hi => clearLengths.stack space k (by omega) (by omega))
    (fun k lo hi => clearLengths.machine space k (by omega) hi)
    (fun k lo hi => clearLengths.stack space k (by omega) (by omega))

theorem ExecFields.allocate {zero : Bool} {contents : RAM} (data : ExecFields domain v m p n)
    (fresh : OutsideDeque v storage size) :
    ExecFields domain v (allocationRAM m zero storage size contents) p n := by
  obtain ⟨stack, machine⟩ := fresh
  apply data.keep <;> intro k lo hi <;> exact allocationRAM.outside (by omega)

theorem ExecFields.initialized (data : ExecFields domain v m p n)
    (entry : DequeCaller domain v caller pc) (space : ArenaSpace domain v workspace slots width)
    (small : count ≤ 255) :
    ExecFields domain v (storageRAM v m workspace count storage) p n := by
  have := entry.top
  have := entry.high
  have := entry.machine
  have := space.headerSize
  obtain ⟨stack, machine⟩ := space.safe
  apply data.keep <;> intro k lo hi <;> exact storageRAM.keep (by omega) (by omega) (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
