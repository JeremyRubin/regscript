import WalkExecSelect

/-! The three work receipt stores do not modify the return stack,
  program, directory, control depth or jump table. -/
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

variable {cur f : Suspended} {fs : List Suspended} {l : Site}
  {b arity : UInt8} {live peak : RoutineDepth.Frames}
  {first len backPC : Nat} {calls : UInt32}

def MeterWrites (v : Registers) (a m : RAM) :=
  ∀ k, (k < v 10+16 ∨ v 10+28 ≤ k) → a k = m k

theorem MeterWrites.stack (same : MeterWrites v a m) (entry : DequeCaller domain v caller pc)
    (k : Nat) (hi : k < v 2+22576) : a k = m k := by
  have := entry.top
  have := entry.machine
  have := entry.high
  exact same k (.inl (by omega))

theorem MeterWrites.driver (same : MeterWrites v a m) (entry : DequeCaller domain v caller pc)
    (state : DriverState domain v m origin program count cur fs)
    (apart : OutsideDeque v origin program.length) :
    DriverState domain v a origin program count cur fs := by
  have := apart.2
  have := state.stack.small
  have stack := same.stack entry
  have data := state.data
  refine ⟨⟨data.bytes.keep (fun k lo hi => same k (by omega)),
      (read_same _ _ (fun k lo hi => same k (by omega))).trans data.programBase,
      (read_same _ _ (fun k lo hi => same k (by omega))).trans data.pool,
      data.directory.fits, data.directory.small, ?_, data.directory.mapped⟩,
    state.stack.keep (fun k _ hi => stack k (by omega)) ?_,
    ⟨(read_same _ _ (fun k _ hi => stack k (by omega))).trans state.current.pointer,
      (read_same _ _ (fun k _ hi => stack k (by omega))).trans state.current.length,
      (read_same _ _ (fun k _ hi => stack k (by omega))).trans state.current.position⟩,
    (read_same _ _ (fun k _ hi => stack k (by omega))).trans state.depth, state.bounds, state.valid⟩
  · unfold poolBase
    exact (read_same _ _ (fun k _ hi => stack k (by omega))).trans data.directory.size
  unfold returnAddress returnBase
  exact fun k _ hi => stack k (by omega)

theorem MeterWrites.control (same : MeterWrites v a m) (entry : DequeCaller domain v caller pc)
    (shared : SharedDepth v m cur live) : SharedDepth v a cur live :=
  ⟨shared.level, (read_same _ _ (fun k _ hi => same.stack entry k (by omega))).trans shared.loops,
    (read_same _ _ (fun k _ hi => same.stack entry k (by omega))).trans shared.definition,
    shared.limits⟩

theorem MeterWrites.target (same : MeterWrites v a m) (entry : DequeCaller domain v caller pc)
    (target : Callee v m origin program count b.toNat first len peak) :
    Callee v a origin program count b.toNat first len peak := by
  have := b.toNat_lt
  have saved (k : Nat) (hi : k < row v b.toNat+24) : a k = m k :=
    same.stack entry k (by unfold row at hi; omega)
  exact ⟨target.number,
    ⟨(read_same _ _ (fun k _ hi => saved k (by omega))).trans target.measured.repeatCount,
      (read_same _ _ (fun k _ hi => saved k (by omega))).trans target.measured.branchCount,
      target.measured.small, target.measured.narrow⟩,
    (read_same _ _ (fun k _ hi => saved k (by omega))).trans target.pointer,
    (read_same _ _ (fun k _ hi => saved k (by omega))).trans target.length, target.span⟩

theorem ExecutionState.charged
    (state : ExecutionState domain v m origin program count addr bytes work calls cur fs)
    (entry : DequeCaller domain v caller pc) (machine : w 10 = v 10) :
    let a := Batch.update w m (Batch.unitCost work) (calls+1)
    MeterWrites v a m ∧
    ExecutionState domain v a origin program count addr bytes (Batch.unitCost work) (calls+1)
      cur fs := by
  let a := Batch.update w m (Batch.unitCost work) (calls+1)
  have same : MeterWrites v a m := fun k h => Batch.update_outside _ _ _ _ _ (by rw [machine]; exact h)
  have data := same.driver entry state.driver state.outside
  have := state.rom.outside.2
  refine ⟨same, data, ?_, state.rom.keep (fun k lo hi => same k (by omega)), state.outside⟩
  obtain ⟨paid, balance, calls⟩ := Batch.update_values w m (Batch.unitCost work) (calls+1)
  rw [machine] at paid balance calls
  exact ⟨paid, balance, calls, data.data.pool⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
