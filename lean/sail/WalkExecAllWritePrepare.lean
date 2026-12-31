import WalkExecAllWriteState
import WalkExecAllMoveStep
import WalkExecAllLiteralMemory

/-! Enter a writer after the charged operands have been read. The
  receipt is fixed here, so later writes need only preserve it. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {slots lengths storage pos cost cursor : Nat}
  {s : Cpu} {w : Registers} {m a z : RAM} {b : UInt8} {args rest : Bytes}
  {work : Work} {calls : UInt32} {st : State}

private theorem Cells.readStep (data : Cells e lengths storage st a)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width) (read : ReadStep e.v m a) :
    Cells e lengths storage st m := by
  -- Only the register portion of the workspace needs to clear the reader stack.
  have span : workspaceSize 0 e.width ≤ workspaceSize slots e.width := by
    simp [workspaceSize]
  have regs : ArenaSpace e.domain e.v e.workspace 0 e.width := by
    have room := arena.room
    have away := arena.safe
    unfold OutsideDeque at away
    exact ⟨by decide, arena.widthBound, by omega,
      fun i lo hi => arena.mapped i lo (by omega), by unfold OutsideDeque; omega⟩
  have gap := space.cells
  apply data.stored entry space arena read.range _ rfl rfl data.clean
  exact data.regs.afterControl regs entry (depth := writerDepth) (by simp [workspaceSize]; omega) read.range

theorem Paid.writeState
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (args ++ rest)
      st s a z work calls cursor w)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (enough : cost ≤ (dispatchState st).remaining)
    (read : ReadStep e.v m a)
    (state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes (bodyCost (Batch.unitCost work) cost) (calls+1)
      (k.reader e.activation e.dir (pos+1+args.length) rest) e.activation.stack) :
    WriteState e lengths storage k (pos+1+args.length) rest
      {dispatchState st with remaining := (dispatchState st).remaining-cost}
      m (bodyCost (Batch.unitCost work) cost) (calls+1) cursor := by
  have total : 1+cost ≤ st.remaining := by
    have := paid.funded
    have := paid.before.balance
    change cost ≤ st.remaining-1 at enough
    omega
  have budget := state.budget
  rw [show bodyCost (Batch.unitCost work) cost = bodyCost work (1+cost)
    from bodyCost.add work 1 _] at budget
  have words := paid.before.words.charged (ticks := 1) paid.before.bound paid.before.balance.symm
    total paid.before.walk.1.2.budget budget (read.range.hash entry)
  have data := paid.data.2.readStep entry space arena read
  refine ⟨state, paid.before.walk.2.read entry read rfl, paid.before.root,
    Scope.readArgs (Scope.readByte paid.before.head).2, read.inactive entry paid.before.idle,
    read.stream entry paid.before.stream, paid.before.remaining, ?_, ?_,
    paid.before.kept.store read.range.store, paid.before.metadata.control entry read.range,
    paid.data.1, ?_⟩
  · exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _) paid.before.bound)
  · simpa only [dispatchState, Nat.sub_sub] using words
  exact ⟨data.regs, data.protected, data.banks, data.clean, data.fits, data.rows, data.backing, data.cursors⟩

theorem WriteState.scratch
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (address : e.addr = 0x1b4f0)
    (same : ∀ i, i < e.v 2-writerDepth ∨ e.v 2 ≤ i → z i = m i) :
    WriteState e lengths storage k pos rest st z work calls cursor := by
  have read : ReadStep e.v z m := fun i away _ _ => same i away
  have := entry.top
  have := entry.high
  have := entry.machine
  refine ⟨?_, ready.frames.read entry read rfl, ready.root, ready.head, read.inactive entry ready.idle,
    read.stream entry ready.stream, ready.remaining, ready.bound,
    ready.words.keep (fun i lo hi => same i (by omega)), ready.kept.store read.range.store,
    ready.metadata.control entry read.range, ready.backed, ready.cells.readStep entry space arena read⟩
  apply readArgs (args := []) ready.state entry address space read
  · exact ready.state.budget.keep fun i lo hi => same i (by omega)
  exact (read_same _ _ fun i lo hi => same i (by omega)).trans ready.state.driver.current.position

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
