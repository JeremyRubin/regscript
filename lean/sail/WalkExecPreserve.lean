import WalkExecDirectReturn

/-! Prove that a RESTORE writes the descriptor mask complement to
  the preservation field, without changing the active reader,
  work receipt, call stack or either set of saved registers. -/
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

variable {cur f : Suspended} {fs gs : List Suspended} {l : Site}
  {b : UInt8} {bs : List UInt8} {calls : UInt32} {live : RoutineDepth.Frames}
variable {mask : Nat}

theorem TableIntact.maskAt (same : TableIntact v a m)
    (data : RuntimeDirectory domain v m program origin addr bytes dir)
    (inside : b.toNat < 255) (field : dir.returns[b.toNat]? = some mask) :
    readLE a 2 (row v b.toNat+24) = mask :=
  (read_same _ _ (fun k lo hi => same.rowBytes inside k (by omega) (by omega))).trans
    (data.masks _ _ field)

theorem preserveWrites : DriverWrites v (Batch.preserve (poolBase v) m mask) m := by
  unfold Batch.preserve poolBase
  exact fun k _ _ away _ => store_outside _ _ _ _ _ (by omega)

theorem preserveSpills : WalkSpills v (Batch.preserve (poolBase v) m mask) m := by
  unfold Batch.preserve poolBase
  exact fun k h => store_outside _ _ _ _ _ (by omega)

theorem DriverState.preserve (state : DriverState domain v m origin program count cur fs)
    (entry : DequeCaller domain v caller pc) :
    DriverState domain v (Batch.preserve (poolBase v) m mask) origin program count cur fs := by
  have same := preserveWrites (v := v) (m := m) (mask := mask)
  have keep (k : Nat) (away : k < v 2+10056 ∨ v 2+10060 ≤ k) :
      Batch.preserve (poolBase v) m mask k = m k :=
    store_outside _ _ _ _ _ (by unfold poolBase; omega)
  refine ⟨state.data.keep entry same, state.stack.keep (fun k lo hi => keep k (by omega)) ?_,
    ⟨(read_same _ _ (fun k lo hi => keep k (by omega))).trans state.current.pointer,
      (read_same _ _ (fun k lo hi => keep k (by omega))).trans state.current.length,
      (read_same _ _ (fun k lo hi => keep k (by omega))).trans state.current.position⟩,
    (read_same _ _ (fun k lo hi => keep k (by omega))).trans state.depth, state.bounds, state.valid⟩
  unfold returnBase
  exact fun k lo hi => keep k (by omega)

theorem ExecutionState.preserve
    (state : ExecutionState domain v m origin program count addr bytes work calls cur fs)
    (entry : DequeCaller domain v caller pc) :
    ExecutionState domain v (Batch.preserve (poolBase v) m mask) origin program count
      addr bytes work calls cur fs :=
  state.driven entry preserveWrites (state.driver.preserve entry)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
