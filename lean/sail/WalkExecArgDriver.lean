import WalkExecArgStack

/-! Transport the driver state to the end of a successful argument
  list. Reconstruct the active reader position from its unread
  suffix while keeping the program, jump table and return stack. -/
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

variable {l : Site} {b id arity : UInt8} {mask dirty index backPC reader take writePC cell : Nat}
  {calls : UInt32} {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
variable {len remaining cursors : Nat} {bs tail rest : List UInt8} {next : Work}
variable {value : List UInt8} {values : List (List UInt8)}

open ReleaseBatch
variable {effects : ReleaseBatch.Effects ReleaseMachine.State} {banks : Bytes}
  {st final : ReleaseMachine.State}

theorem ArgSpace.cursor (space : ArgSpace domain v workspace width origin program.length)
    (valid : cur.valid program) :
    ArgSpace domain v workspace width (origin+cur.first) cur.len := by
  have := valid.2
  have := space.nonnull
  have := space.input
  have := space.separate
  have away := space.outside
  unfold OutsideWrite at away
  exact ⟨space.toRegisterSpace, space.machine, by omega, by unfold OutsideWrite; omega,
    by omega, by omega⟩

theorem ArgWrites.driverData (writes : ArgWrites v w workspace width a m) (visit : Writer v w)
    (entry : DequeCaller domain v caller pc)
    (space : ArgSpace domain v workspace width origin program.length)
    (data : DriverData domain v m origin program count) : DriverData domain v a origin program count := by
  have machine := writes.machineByte visit entry space
  have := visit.stack
  refine ⟨data.bytes.keep (writes.operands visit space), (read_same _ _ ?_).trans data.programBase,
    (read_same _ _ ?_).trans data.pool, data.directory.fits, data.directory.small,
    (read_same _ _ ?_).trans data.directory.size, data.directory.mapped⟩
  · exact fun k lo hi => machine k (by omega) (by omega) (by omega)
  · exact fun k lo hi => machine k (by omega) (by omega) (by omega)
  intro k lo hi
  unfold poolBase at lo hi
  exact writes.localByte visit entry space.toRegisterSpace k (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem ArgWrites.driver (writes : ArgWrites v w workspace width a m) (visit : Writer v w)
    (entry : DequeCaller domain v caller pc)
    (space : ArgSpace domain v workspace width origin program.length)
    (state : DriverState domain v m origin program count cur fs)
    (input : Batch.Operands domain w (poolBase v) (origin+cur.first) cur.len a rest) :
    DriverState domain v a origin program count (cur.afterArgs rest) fs := by
  have := visit.stack
  have reader := input.reader
  rw [visit.reader] at reader
  refine ⟨writes.driverData visit entry space state.data,
    writes.returns visit entry space.toRegisterSpace state.stack,
    ⟨reader.data, reader.size, reader.pos⟩, (read_same _ _ ?_).trans state.depth,
    ⟨Nat.sub_le _ _, state.bounds.2⟩, state.valid⟩
  exact fun k lo hi => writes.localByte visit entry space.toRegisterSpace k
    (by omega) (by omega) (by omega) (by omega) (by omega)

theorem ArgWrites.executed (writes : ArgWrites v w workspace width a m) (visit : Writer v w)
    (entry : DequeCaller domain v caller pc)
    (space : ArgSpace domain v workspace width origin program.length)
    (constants : ArgSpace domain v workspace width addr bytes.length)
    (state : ExecutionState domain v m origin program count addr bytes work calls cur fs)
    (finished : ArgState domain v w a workspace width (origin+cur.first) cur.len id arity
      next calls rest final) :
    ExecutionState domain v a origin program count addr bytes next calls (cur.afterArgs rest) fs :=
  ⟨writes.driver visit entry space state.driver finished.input, finished.budget,
    state.rom.keep (writes.operands visit constants), state.outside⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
