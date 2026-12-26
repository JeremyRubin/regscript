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

/-- Both writer routes can spill below the caller. Only the shadow route
    marks a dirty bit, and only the ordinary route writes the workspace. -/
def RegisterWrites (v : Registers) (workspace width : Nat) (a m : RAM) :=
  ∀ k, (k < v 2-execStackDepth ∨ v 2-40 ≤ k) →
    (k < v 2+10058 ∨ v 2+10060 ≤ k) → (k < v 2+10560 ∨ v 2+18390 ≤ k) →
    (k < workspace+1036 ∨ workspace+1066 ≤ k) →
    (k < workspace+3080 ∨ workspace+3080+15*width ≤ k) → a k = m k

theorem CellWrites.toRegisters (same : CellWrites v workspace width index a m)
    (small : index < 15) : RegisterWrites v workspace width a m :=
  fun _ sp _ _ lengths bytes => same.keep small sp lengths bytes

theorem RegisterWrites.write {n : Nat}
    (room : execStackDepth ≤ v 2) (sp : v 2-writerDepth ≤ t 2 ∧ t 2+40 ≤ v 2)
    (small : index < 15) (bound : n ≤ 520) (fits : ordinarySlot v m index → n ≤ width) :
    RegisterWrites v workspace width (registerRAM v t m workspace width index src n) m := by
  intro k scratch dirty shadow lengths bytes
  exact registerRAM.keep small bound fits (by omega) (by unfold CellWrite.base; omega)
    shadow dirty lengths bytes

theorem RegisterWrites.stack (same : RegisterWrites v workspace width a m)
    (space : MoveSpace domain v origin size romSize workspace width)
    (slot : (v 2-40 ≤ k ∧ k < v 2+10058) ∨ (v 2+10060 ≤ k ∧ k < v 2+10560) ∨
      (v 2+18390 ≤ k ∧ k < v 2+22576)) : a k = m k := by
  have := space.cells
  have := space.room
  exact same k (by omega) (by omega) (by omega) (by omega) (by omega)

theorem RegisterWrites.machine (same : RegisterWrites v workspace width a m)
    (arena : ArenaSpace domain v workspace slots width)
    (entry : DequeCaller domain v caller pc)
    (lo : v 10 ≤ k) (hi : k < v 10+352) : a k = m k := by
  have gap := arena.safe.2
  unfold workspaceSize at gap
  have := entry.machine
  have := entry.high
  have := entry.top
  exact same k (by omega) (by omega) (by omega) (by omega) (by omega)

theorem RegisterWrites.spills (same : RegisterWrites v workspace width a m)
    (space : MoveSpace domain v origin size romSize workspace width) : WalkSpills v a m :=
  fun _ saved => same.stack space (by omega)

theorem RegisterWrites.fields (same : RegisterWrites v workspace width a m)
    (arena : ArenaSpace domain v workspace slots width)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v origin size romSize workspace width)
    (old : RegisterFields v m workspace width) : RegisterFields v a workspace width := by
  have := space.cells
  refine ⟨(read_same _ _ ?_).trans old.pool, (read_same _ _ ?_).trans old.shadow,
    (read_same _ _ ?_).trans old.pointer, (read_same _ _ ?_).trans old.size⟩
  · exact fun _ lo hi => same.machine arena entry (by omega) (by omega)
  · exact fun _ lo hi => same.stack space (by omega)
  · exact fun _ lo hi => same.machine arena entry (by omega) (by omega)
  exact fun i lo hi => same i (by omega) (by omega) (by omega) (by omega) (by omega)

theorem RegisterWrites.executed (same : RegisterWrites v workspace width a m)
    (arena : ArenaSpace domain v workspace slots width)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v origin program.length bytes.length workspace width)
    (apart : WorkspaceSeparation workspace slots width origin program.length 0x19188 bytes.length)
    (state : ExecutionState domain v m origin program count 0x19188 bytes work calls cur fs) :
    ExecutionState domain v a origin program count 0x19188 bytes work calls cur fs := by
  have wire := space.wire
  have rom := space.rom
  have input := apart.wire
  have tables := apart.rom
  unfold AwayFromWorkspace workspaceSize at input tables
  have data := state.driver.data
  have stack := fun k => same.stack (k := k) space
  have machine := fun k => same.machine (k := k) arena entry
  have kept : DriverData domain v a origin program count := by
    refine ⟨data.bytes.keep ?_, (read_same _ _ ?_).trans data.programBase,
      (read_same _ _ ?_).trans data.pool, data.directory.fits, data.directory.small,
      (read_same _ _ ?_).trans data.directory.size, data.directory.mapped⟩
    · exact fun k lo hi => same k (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact fun k lo hi => machine k (by omega) (by omega)
    · exact fun k lo hi => machine k (by omega) (by omega)
    unfold poolBase
    exact fun k lo hi => stack k (by omega)
  have returns : ReturnStack v a fs := by
    apply state.driver.stack.keep
    · exact fun k lo hi => stack k (by omega)
    have := state.driver.stack.small
    unfold returnAddress returnBase
    exact fun k lo hi => stack k (by omega)
  have active := state.driver.current
  refine ⟨⟨kept, returns, ⟨(read_same _ _ ?_).trans active.pointer,
    (read_same _ _ ?_).trans active.length, (read_same _ _ ?_).trans active.position⟩,
    (read_same _ _ ?_).trans state.driver.depth, state.driver.bounds, state.driver.valid⟩,
    state.budget.keep machine, state.rom.keep ?_, state.outside⟩
  · exact fun k lo hi => stack k (by omega)
  · exact fun k lo hi => stack k (by omega)
  · exact fun k lo hi => stack k (by omega)
  · exact fun k lo hi => stack k (by omega)
  exact fun k lo hi => same k (by omega) (by omega) (by omega) (by omega) (by omega)

theorem RegisterWrites.live (same : RegisterWrites v workspace width a m)
    (arena : ArenaSpace domain v workspace slots width)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v origin size romSize workspace width)
    (data : LiveFrames v m cur frames ids) (idle : Inactive v m ids) :
    LiveFrames v a cur frames ids ∧ Inactive v a ids := by
  have stack := fun k => same.stack (k := k) space
  have active : readLE a 1 (v 10+65) = readLE m 1 (v 10+65) :=
    read_same _ _ fun k lo hi => same.machine arena entry (by omega) (by omega)
  refine ⟨⟨data.level, data.stack.keep data.small data.limited ?_,
    (read_same _ _ ?_).trans data.definition, data.count, data.limited, data.branches,
    fun ne => active.trans (data.active ne)⟩, fun empty => active.trans (idle empty)⟩
  · intro i where_
    change (v 2+10088+24 ≤ i ∧ i < v 2+10088+472) ∨ i = v 10+64 at where_
    rcases where_ with h | h
    · exact stack i (by omega)
    exact same.machine arena entry (by omega) (by omega)
  exact fun k lo hi => stack k (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
