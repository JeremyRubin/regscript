import WalkExecAllBaseSource
import WalkExecAllPushArea
import WalkExecAllStreamCursor

/-! A cursor edit changes one workspace word and the matching age.
  No bank value moves, including in the implicit-length layout. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge Native.Execute

variable {e : Main} {fs : List Suspended} {m a z : RAM} {slot value lengths storage slots pos cursor : Nat}
  {k : Scope} {st : State} {work : Work} {calls : UInt32} {rest : Bytes}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}

def CursorUpdate (e : Main) (z m : RAM) :=
  ∀ i, (i < e.workspace+16 ∨ e.workspace+1036 ≤ i) → z i = m i

theorem CursorUpdate.banks (same : CursorUpdate e z m)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (data : Cells e lengths storage st m) :
    MoveBanks e.domain e.v z e.workspace e.width lengths storage st.banks := by
  intro _ stored _ t more machine scratch
  have later := more.store.trans stored
  have commute {a : RAM} (writes : StoreWrites e.v e.workspace e.width a z) :
      ∃ b, StoreWrites e.v e.workspace e.width b m ∧ CursorUpdate e a b := by
    refine ⟨fun i => if i < e.workspace+16 ∨ e.workspace+1036 ≤ i then a i else m i, ?_, ?_⟩
    · intro i sp pos fee flags headers payload
      dsimp only
      split
      · exact (writes i sp pos fee flags headers payload).trans (same i (by assumption))
      rfl
    exact fun i away => (if_pos away).symm
  obtain ⟨r, writes, update⟩ := commute later
  have rows := data.rows.stored entry arena writes
  have view := data.banks writes (RangeWrites.refl e.v r) machine scratch
  have := arena.headerSize
  have := arena.safe.1
  have := arena.safe.2
  have := entry.low
  refine ⟨(read_same _ _ ?_).trans view.pointer, view.room, view.mapped,
    (read_same _ _ ?_).trans view.count, view.bound,
    (read_same _ _ ?_).trans view.table, (read_same _ _ ?_).trans view.base, ?_⟩
  · exact fun i lo hi => update i (by omega)
  · exact fun i lo hi => update i (by unfold poolBase at lo hi; omega)
  · exact fun i lo hi => update i (by unfold poolBase at lo hi; omega)
  · exact fun i lo hi => update i (by unfold poolBase at lo hi; omega)
  intro id bank found
  obtain ⟨b, first, row, decl⟩ := rows.row id bank found
  obtain ⟨_, _, old⟩ := view.cells id bank found
  have := (List.getElem?_eq_some_iff.mp found).choose
  have := rows.limit
  refine ⟨b, first, (row.keep ?_).row, ?_⟩
  · intro i lo hi
    unfold poolBase at lo hi
    exact update i (by omega)
  intro j xs live
  have fits := data.fits bank (List.mem_of_getElem? found) xs (List.mem_of_getElem? live)
  rw [row.shape] at fits
  apply row.keepStored fits (row.values old live)
  intro i byte
  have valid := SourceOp.wrapped.small row.row.cursor
    (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp live).choose row.row.live)
  rcases byte with payload | ⟨side, lo, hi⟩
  · obtain ⟨low, high⟩ := (rows.placement decl).slot (storage := storage) valid
    have := data.backing.workspace
    exact update i (by omega)
  have := (rows.side side).2
  exact update i (by omega)

private theorem CursorUpdate.executed (same : CursorUpdate e z m)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (apart : WorkspaceSeparation e.workspace slots e.width (e.caller 11) e.program.length
      e.addr e.bytes.length)
    (state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes work calls (k.reader e.activation e.dir pos rest) fs) :
    ExecutionState e.domain e.v z (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes work calls (k.reader e.activation e.dir pos rest) fs := by
  have := arena.headerSize
  have := arena.safe.1
  have := arena.safe.2
  have wire := apart.wire
  have rom := apart.rom
  unfold AwayFromWorkspace at wire rom
  have data := state.driver.data
  have kept : DriverData e.domain e.v z (e.caller 11) e.program e.dir.routines.length := by
    refine ⟨data.bytes.keep ?_, (read_same _ _ ?_).trans data.programBase,
      (read_same _ _ ?_).trans data.pool, data.directory.fits, data.directory.small,
      (read_same _ _ ?_).trans data.directory.size, data.directory.mapped⟩
    all_goals intro i lo hi; try unfold poolBase at lo hi
    all_goals exact same i (by omega)
  have returns : ReturnStack e.v z fs := by
    apply state.driver.stack.keep
    · exact fun i lo hi => same i (by omega)
    have := state.driver.stack.small
    unfold returnAddress returnBase
    exact fun i lo hi => same i (by omega)
  have active := state.driver.current
  refine ⟨⟨kept, returns, ⟨(read_same _ _ ?_).trans active.pointer,
    (read_same _ _ ?_).trans active.length, (read_same _ _ ?_).trans active.position⟩,
    (read_same _ _ ?_).trans state.driver.depth, state.driver.bounds, state.driver.valid⟩,
    state.budget.keep ?_, state.rom.keep ?_, state.outside⟩
  all_goals exact fun i lo hi => same i (by omega)

theorem WriteState.cursorAge
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (apart : WorkspaceSeparation e.workspace slots e.width (e.caller 11) e.program.length
      e.addr e.bytes.length)
    (inside : slot < st.ages.length) (fits : value < 2^32) :
    WriteState e lengths storage k pos rest {st with ages := st.ages.set slot value}
      (storeLE m 4 (e.workspace+16+4 * slot) value) work calls cursor := by
  let z := storeLE m 4 (e.workspace+16+4 * slot) value
  have data := ready.cells
  have := data.cursors.small
  have := data.cursors.length
  have := handler.arena.headerSize
  have := handler.arena.safe.1
  have := handler.arena.safe.2
  have same : CursorUpdate e z m := fun i away => store_outside _ _ _ _ _ (by omega)
  have kept : CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) m z :=
    fun i live _ => same i (by have := live.tables; omega)
  have machine : ∀ i, e.v 10 ≤ i → i < e.v 10+360 → z i = m i :=
    fun i lo hi => same i (by omega)
  have metadata := ready.metadata.keep (fun i field => same i (by omega))
    (fun i relevant => same i (by omega))
    (ready.metadata.active.keep (fun i lo hi => same i (by omega)) kept)
    (ready.metadata.cache.machine machine)
  have live : SameRegisters e.v e.workspace e.width z m :=
    fun i region => same i (by omega)
  have registers : CallRegisters e.v z e.workspace e.width st.registers := by
    have regs := data.regs
    refine ⟨⟨(read_same _ _ ?_).trans regs.fields.pool,
      (read_same _ _ ?_).trans regs.fields.shadow, (read_same _ _ ?_).trans regs.fields.pointer,
      (read_same _ _ ?_).trans regs.fields.size⟩, regs.view.keep live⟩
    all_goals exact fun i lo hi => same i (by omega)
  have counters := ready.words.keep (fun i lo hi => same i (by omega))
  have active : readLE z 1 (e.v 10+73) = readLE m 1 (e.v 10+73) :=
    read_same _ _ fun i lo hi => same i (by omega)
  have frames := ready.frames
  refine ⟨same.executed handler.arena apart ready.state,
    ⟨frames.level, frames.stack.keep frames.small frames.limited ?_,
      (read_same _ _ (fun i lo hi => same i (by omega))).trans frames.definition,
      frames.count, frames.limited, frames.branches, fun ne => active.trans (frames.active ne)⟩,
    ready.root, ready.head, fun empty => active.trans (ready.idle empty),
    ready.stream.keep (fun i lo hi => same i (by omega)), ready.remaining, ready.bound,
    ⟨counters.spent, counters.remaining, counters.dispatched, counters.hashCalls, counters.hashBlocks⟩,
    fun i live away => (kept i live away).trans (ready.kept i live away), metadata, ready.backed,
    ⟨registers, data.protected.trans (.keep live),
      same.banks handler.ctrl.entry handler.arena data, data.clean, data.fits,
      data.rows.keep (fun i lo hi => same i (by omega)), data.backing,
      data.cursors.set handler.arena slot inside value fits⟩⟩
  intro i where_
  change (e.v 2+10088+24 ≤ i ∧ i < e.v 2+10088+472) ∨ i = e.v 10+72 at where_
  exact same i (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
