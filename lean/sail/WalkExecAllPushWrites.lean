import WalkExecAllPushProtected

/-! Exclude the bank table from the unchanged control state.
  PushRows tracks each affected row independently. The driver still
  observes the same cursor, receipt, registers and saved frames. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge Native.Execute

variable {e : Main} {fs : List Suspended} {m z : RAM} {u : Registers} {file : Register → Bytes}
  {b : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank} {first lengths storage p : Nat}
  {xs : Bytes} {cur : Suspended} {work : Work} {calls : UInt32}
  {frames : List Saved} {ids : List Nat}

structure PushWrites (e : Main) (sp : Nat) (z m : RAM) : Prop where
  top : sp ≤ e.v 2
  stack : ∀ k, sp ≤ k → k < e.v 2+22576 →
    (k < e.v 2+8184 ∨ e.v 2+9720 ≤ k) → z k = m k
  machine : ∀ k, e.v 10 ≤ k → k < e.v 10+360 → z k = m k
  wire : ∀ k, e.caller 11 ≤ k → k < e.caller 11+e.program.length → z k = m k
  rom : ∀ k, e.addr ≤ k → k < e.addr+e.bytes.length → z k = m k
  regs : ∀ k, (e.workspace+16 ≤ k ∧ k < e.workspace+2046) ∨
    (e.workspace+4056 ≤ k ∧ k < e.workspace+4060) ∨
    (e.workspace+4080 ≤ k ∧ k < e.workspace+4080+15*e.width) → z k = m k
  caller : CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) m z

theorem PushWrites.written (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (address : e.addr = 0x1b078) (sp : e.v 2-writerDepth ≤ u 2 ∧ u 2 ≤ e.v 2)
    (safe : let i := Deque.index first bank.values.length b.capacity
            PushProtected e lengths i (SourceOp.slotPtr storage b i) xs.length b) :
    PushWrites e (u 2) (PushOp.written u m (poolBase e.v) lengths storage p xs bank b first) m := by
  let i := Deque.index first bank.values.length b.capacity
  let dest := SourceOp.slotPtr storage b i
  let tmp := PushOp.saved u m
  let copy := PushOp.copied tmp b lengths i dest p xs.length
  have := space.room
  have := entry.machine
  have := entry.high
  have := entry.top
  have preserve (k : Nat) (saved : k < e.v 2-execStackDepth ∨ u 2 ≤ k)
      (count : k < e.v 2+8196 ∨ e.v 2+8200 ≤ k) :
      PushOp.increment copy (poolBase e.v) bank.values.length k = m k ↔ copy k = tmp k := by
    rw [PushOp.increment, store_outside _ _ _ _ _ (by unfold poolBase; omega),
      show tmp k = m k from PushOp.saved.keep (by omega) (by unfold PushOp.base; omega)]
  constructor
  · exact sp.2
  · intro k lo hi away
    exact (preserve k (by omega) (by omega)).mpr (PushOp.copied.keep (safe.stack k (by omega) hi))
  · intro k lo hi
    exact (preserve k (by omega) (by omega)).mpr (PushOp.copied.keep (safe.machine k lo hi))
  · intro k lo hi
    have := space.wire
    exact (preserve k (by omega) (by omega)).mpr (PushOp.copied.keep (safe.wire k lo hi))
  · intro k lo hi
    have := space.rom
    exact (preserve k (by omega) (by omega)).mpr (PushOp.copied.keep (safe.rom k lo hi))
  · intro k region
    have := space.cells
    exact (preserve k (by omega) (by omega)).mpr (PushOp.copied.keep (safe.regs k region))
  intro k byte away
  have := byte.stack
  exact (preserve k (by omega) (by omega)).mpr
    (safe.caller tmp copy (fun _ outside => PushOp.copied.keep outside) k byte away)

variable {sp : Nat}

theorem PushWrites.executed (same : PushWrites e sp z m)
    (state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes work calls cur fs) :
    ExecutionState e.domain e.v z (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes work calls cur fs := by
  have := same.top
  have data := state.driver.data
  have kept : DriverData e.domain e.v z (e.caller 11) e.program e.dir.routines.length := by
    refine ⟨data.bytes.keep same.wire, (read_same _ _ ?_).trans data.programBase,
      (read_same _ _ ?_).trans data.pool, data.directory.fits, data.directory.small,
      (read_same _ _ ?_).trans data.directory.size, data.directory.mapped⟩
    · exact fun k lo hi => same.machine k (by omega) (by omega)
    · exact fun k lo hi => same.machine k (by omega) (by omega)
    unfold poolBase
    exact fun k lo hi => same.stack k (by omega) (by omega) (by omega)
  have returns : ReturnStack e.v z fs := by
    apply state.driver.stack.keep
    · exact fun k lo hi => same.stack k (by omega) (by omega) (by omega)
    have := state.driver.stack.small
    unfold returnAddress returnBase
    exact fun k lo hi => same.stack k (by omega) (by omega) (by omega)
  have active := state.driver.current
  refine ⟨⟨kept, returns, ⟨(read_same _ _ ?_).trans active.pointer,
    (read_same _ _ ?_).trans active.length, (read_same _ _ ?_).trans active.position⟩,
    (read_same _ _ ?_).trans state.driver.depth, state.driver.bounds, state.driver.valid⟩,
    state.budget.keep same.machine, state.rom.keep same.rom, state.outside⟩
  all_goals exact fun k lo hi => same.stack k (by omega) (by omega) (by omega)

theorem PushWrites.live (same : PushWrites e sp z m)
    (data : LiveFrames e.v m cur frames ids) (idle : Inactive e.v m ids) :
    LiveFrames e.v z cur frames ids ∧ Inactive e.v z ids := by
  have := same.top
  have active : readLE z 1 (e.v 10+73) = readLE m 1 (e.v 10+73) :=
    read_same _ _ fun i lo hi => same.machine i (by omega) (by omega)
  refine ⟨⟨data.level, data.stack.keep data.small data.limited ?_,
    (read_same _ _ ?_).trans data.definition, data.count, data.limited, data.branches,
    fun ne => active.trans (data.active ne)⟩, fun empty => active.trans (idle empty)⟩
  · intro i where_
    change (e.v 2+10088+24 ≤ i ∧ i < e.v 2+10088+472) ∨ i = e.v 10+72 at where_
    rcases where_ with h | h
    · exact same.stack i (by omega) (by omega) (by omega)
    exact same.machine i (by omega) (by omega)
  exact fun k lo hi => same.stack k (by omega) (by omega) (by omega)

theorem PushWrites.sameRegisters (same : PushWrites e sp z m) :
    SameRegisters e.v e.workspace e.width z m := by
  have := same.top
  intro k region
  rcases region with active | shadow | lengths | data
  · exact same.stack k (by omega) (by omega) (by omega)
  · exact same.stack k (by omega) (by omega) (by omega)
  · exact same.regs k (.inl (by omega))
  exact same.regs k (.inr (.inr data))

theorem PushWrites.registers (same : PushWrites e sp z m)
    (regs : CallRegisters e.v m e.workspace e.width file) :
    CallRegisters e.v z e.workspace e.width file := by
  have := same.top
  refine ⟨⟨(read_same _ _ ?_).trans regs.fields.pool,
    (read_same _ _ ?_).trans regs.fields.shadow, (read_same _ _ ?_).trans regs.fields.pointer,
    (read_same _ _ ?_).trans regs.fields.size⟩, regs.view.keep same.sameRegisters⟩
  · exact fun k lo hi => same.machine k (by omega) (by omega)
  · exact fun k lo hi => same.stack k (by omega) (by omega) (by omega)
  · exact fun k lo hi => same.machine k lo (by omega)
  · exact fun k lo hi => same.regs k (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
