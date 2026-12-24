import WalkExecStoreCell
import WalkExecVerifyRun

/-! Carry the driver, saved frames and inactive flag through the
  cell write. The program and linked tables are outside the arena. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId Verifier CSource.Charge ReleaseBatch

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {v w t u caller : Registers}
  {text bytes : List Nat} {pc site start addr policy workspace width slots owner count index src : Nat}
  {program bs : List UInt8} {b sel : UInt8} {file : Register → Bytes}
  {cur : Suspended} {fs : List Suspended} {work next : Work} {calls : UInt32}
  {origin size romSize k : Nat}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {l : Site}
  {byte operand source writer cell take reader : Nat}

theorem CellWrites.executed (same : CellWrites v workspace width index a m)
    (small : index < 15) (arena : ArenaSpace domain v workspace slots width)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v origin program.length bytes.length workspace width)
    (apart : WorkspaceSeparation workspace slots width origin program.length 0x1b078 bytes.length)
    (state : ExecutionState domain v m origin program count 0x1b078 bytes work calls cur fs) :
    ExecutionState domain v a origin program count 0x1b078 bytes work calls cur fs := by
  have wire := space.wire
  have rom := space.rom
  have input := apart.wire
  have tables := apart.rom
  unfold AwayFromWorkspace workspaceSize at input tables
  have data := state.driver.data
  have stack := fun k => same.stack (k := k) small arena space
  have machine := fun k => same.machine (k := k) small arena entry
  have kept : DriverData domain v a origin program count := by
    refine ⟨data.bytes.keep ?_, (read_same _ _ ?_).trans data.programBase,
      (read_same _ _ ?_).trans data.pool, data.directory.fits, data.directory.small,
      (read_same _ _ ?_).trans data.directory.size, data.directory.mapped⟩
    · exact fun k lo hi => same.keep small arena.widthBound.1 (by omega) (by omega) (by omega)
    · exact fun k lo hi => machine k (by omega) (by omega)
    · exact fun k lo hi => machine k (by omega) (by omega)
    unfold poolBase
    exact fun k lo hi => stack k (by omega) (by omega)
  have returns : ReturnStack v a fs := by
    apply state.driver.stack.keep
    · exact fun k lo hi => stack k (by omega) (by omega)
    have := state.driver.stack.small
    unfold returnAddress returnBase
    exact fun k lo hi => stack k (by omega) (by omega)
  have active := state.driver.current
  refine ⟨⟨kept, returns, ⟨(read_same _ _ ?_).trans active.pointer,
    (read_same _ _ ?_).trans active.length, (read_same _ _ ?_).trans active.position⟩,
    (read_same _ _ ?_).trans state.driver.depth, state.driver.bounds, state.driver.valid⟩,
    state.budget.keep machine, state.rom.keep ?_, state.outside⟩
  · exact fun k lo hi => stack k (by omega) (by omega)
  · exact fun k lo hi => stack k (by omega) (by omega)
  · exact fun k lo hi => stack k (by omega) (by omega)
  · exact fun k lo hi => stack k (by omega) (by omega)
  exact fun k lo hi => same.keep small arena.widthBound.1 (by omega) (by omega) (by omega)

theorem CellWrites.live (same : CellWrites v workspace width index a m)
    (small : index < 15) (arena : ArenaSpace domain v workspace slots width)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v origin size romSize workspace width)
    (data : LiveFrames v m cur frames ids) (idle : Inactive v m ids) :
    LiveFrames v a cur frames ids ∧ Inactive v a ids := by
  have stack := fun k => same.stack (k := k) small arena space
  have active : readLE a 1 (v 10+73) = readLE m 1 (v 10+73) :=
    read_same _ _ fun k lo hi => same.machine small arena entry (by omega) (by omega)
  refine ⟨⟨data.level, data.stack.keep data.small data.limited ?_,
    (read_same _ _ ?_).trans data.definition, data.count, data.limited, data.branches,
    fun ne => active.trans (data.active ne)⟩, fun empty => active.trans (idle empty)⟩
  · intro i where_
    change (v 2+10088+24 ≤ i ∧ i < v 2+10088+472) ∨ i = v 10+72 at where_
    rcases where_ with h | h
    · exact stack i (by omega) (by omega)
    exact same.machine small arena entry (by omega) (by omega)
  exact fun k lo hi => stack k (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
