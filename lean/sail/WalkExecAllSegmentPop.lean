import WalkExecAllCells
import WalkExecAllPushArea

/-! A plural segment consumes a suffix of bank zero. The moving
  count leaves the front cursor, the retained slots and the other
  banks unchanged, even if the live queue wraps in the arena. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open ReleaseBatch Verifier

variable {e : Main} {lengths storage slots first n k : Nat} {st : State}
  {m a z : RAM} {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {b : ReleaseDirectory.Bank}

private theorem popHead
    (row : PushOp.Bank e.domain m (poolBase e.v) lengths storage bank b first)
    (small : n ≤ bank.values.length)
    (same : ∀ j, j < poolBase e.v+12 ∨ poolBase e.v+16 ≤ j → a j = m j)
    (count : readLE a 4 (poolBase e.v+12) = n) :
    PushOp.Bank e.domain a (poolBase e.v) lengths storage
      {bank with values := bank.values.take n} b first := by
  have r := row.row
  refine ⟨?_, row.shape, row.stride, row.side⟩
  change SourceOp.Row _ _ _ _ _ _ (bank.values.take n).length
  rw [List.length_take, Nat.min_eq_left small]
  refine ⟨r.room, r.mapped, ?_, ?_, ?_, count, ?_, ?_, r.cursor,
    Nat.le_trans small r.live, r.positive, r.limit, r.space⟩
  all_goals refine (read_same _ _ (fun j lo hi => same j (by omega))).trans ?_
  exact r.offset
  exact r.capacity
  exact r.start
  exact r.width
  exact r.stride

private theorem popRows
    (rows : PushRows e.domain e.v m e.workspace lengths storage e.dir (bank::banks))
    (small : n ≤ bank.values.length)
    (same : ∀ j, j < poolBase e.v+12 ∨ poolBase e.v+16 ≤ j → a j = m j)
    (count : readLE a 4 (poolBase e.v+12) = n) :
    PushRows e.domain e.v a e.workspace lengths storage e.dir
      ({bank with values := bank.values.take n}::banks) := by
  refine ⟨rows.plan, rows.count, rows.limit, rows.table, ?_⟩
  intro id source lookup
  cases id with
  | zero =>
    cases lookup
    obtain ⟨desc, start, data, decl⟩ := rows.row 0 bank rfl
    exact ⟨desc, start, popHead data small same count, decl⟩
  | succ id =>
    obtain ⟨desc, start, data, decl⟩ := rows.row (id+1) source lookup
    exact ⟨desc, start, data.keep (fun j lo _ => same j (by omega)), decl⟩

/-- Both inline and side-table lengths survive the count write and
    any intervening register stores allowed by the source invariant. -/
private theorem popSlot {id i : Nat}
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (backing : BankBacking e.domain e.v e.owner e.dir (e.caller 11) e.program.length
      e.addr e.bytes.length e.workspace e.width storage)
    (rows : PushRows e.domain e.v m e.workspace lengths storage e.dir banks)
    (decl : (residentBanks e.dir.banks)[id]? = some b) (valid : i < b.capacity)
    (same : ∀ j, j < poolBase e.v+12 ∨ poolBase e.v+16 ≤ j → a j = m j)
    (writes : StoreWrites e.v e.workspace e.width z a)
    (j : Nat) (byte : PushOp.SlotByte b lengths storage i j) : z j = m j := by
  have far : (j < e.v 2-execStackDepth ∨ e.v 2+22576 ≤ j) ∧
      (j < e.v 10 ∨ e.v 10+360 ≤ j) ∧
      (j < e.workspace+2016 ∨ e.workspace+2046 ≤ j) ∧
      (j < e.workspace+4080 ∨ e.workspace+4080+15*e.width ≤ j) := by
    rcases byte with payload | ⟨side, lo, hi⟩
    · obtain ⟨low, high⟩ := (rows.placement decl).slot (storage := storage) valid
      have := backing.stack
      have := backing.machine
      have := backing.workspace
      omega
    obtain ⟨empty, ptr⟩ := rows.side side
    rw [empty] at decl
    have cap : b.capacity = 1000 := by
      cases id with
      | zero => cases decl; rfl
      | succ => contradiction
    have := space.cells
    have gap := arena.safe.2
    unfold workspaceSize at gap
    omega
  rw [writes j (by omega) (by omega) (by omega) (by omega) far.2.2.1 far.2.2.2]
  exact same j (by unfold poolBase; omega)

private theorem popBanks
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (backing : BankBacking e.domain e.v e.owner e.dir (e.caller 11) e.program.length
      e.addr e.bytes.length e.workspace e.width storage)
    (view : MoveBanks e.domain e.v m e.workspace e.width lengths storage (bank::banks))
    (rows : PushRows e.domain e.v m e.workspace lengths storage e.dir (bank::banks))
    (fits : ∀ source ∈ bank::banks, ∀ xs ∈ source.values, xs.length ≤ source.shape.width)
    (small : n ≤ bank.values.length)
    (same : ∀ j, j < poolBase e.v+12 ∨ poolBase e.v+16 ≤ j → a j = m j)
    (count : readLE a 4 (poolBase e.v+12) = n) :
    MoveBanks e.domain e.v a e.workspace e.width lengths storage
      ({bank with values := bank.values.take n}::banks) := by
  intro later stored z t more machine scratch
  have writes := more.store.trans stored
  have old := view (RangeWrites.refl e.v m).store (RangeWrites.refl e.v m) machine scratch
  have := entry.top
  have := entry.machine
  have := entry.high
  obtain ⟨stack, gap⟩ := arena.safe
  unfold workspaceSize at stack gap
  have kept (j : Nat) (region : (e.v 2+8184 ≤ j ∧ j < e.v 2+9776) ∨
      (e.v 10+352 ≤ j ∧ j < e.v 10+360)) : z j = a j :=
    writes j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have unchanged (j : Nat) (region : (e.v 2+8184 ≤ j ∧ j < e.v 2+9776) ∨
      (e.v 10+352 ≤ j ∧ j < e.v 10+360))
      (away : j < poolBase e.v+12 ∨ poolBase e.v+16 ≤ j) : z j = m j :=
    (kept j region).trans (same j away)
  refine ⟨(read_same _ _ ?_).trans old.pointer, old.room, old.mapped,
    (read_same _ _ ?_).trans old.count, old.bound, (read_same _ _ ?_).trans old.table,
    (read_same _ _ ?_).trans old.base, ?_⟩
  · exact fun j lo hi => unchanged j (by omega) (by unfold poolBase; omega)
  · exact fun j lo hi => unchanged j (by unfold poolBase at lo hi; omega) (by omega)
  · exact fun j lo hi => unchanged j (by unfold poolBase at lo hi; omega) (by omega)
  · exact fun j lo hi => unchanged j (by unfold poolBase at lo hi; omega) (by omega)
  have preserve (id : Nat) (source : ReleaseMachine.Bank) (desc : ReleaseDirectory.Bank)
      (start j : Nat) (xs : Bytes) (lookup : (bank::banks)[id]? = some source)
      (item : source.values[j]? = some xs)
      (row : PushOp.Bank e.domain m (poolBase e.v+24 * id) lengths storage source desc start)
      (decl : (residentBanks e.dir.banks)[id]? = some desc) :
      let index := Deque.index start j desc.capacity
      SourceOp.Stored e.domain z (t 10) (t 12) lengths index
        (SourceOp.slotPtr storage desc index) desc xs := by
    obtain ⟨_, _, cells⟩ := old.cells id source lookup
    have size := fits source (List.mem_of_getElem? lookup) xs (List.mem_of_getElem? item)
    rw [row.shape] at size
    have valid := SourceOp.wrapped.small row.row.cursor
      (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp item).choose row.row.live)
    exact row.keepStored size (row.values cells item)
      (popSlot space arena backing rows decl valid same writes)
  intro id source lookup
  cases id with
  | zero =>
    cases lookup
    obtain ⟨desc, start, row, decl⟩ := rows.row 0 bank rfl
    have after := popHead row small same count
    refine ⟨desc, start, (after.keep (a := z) (fun j lo hi =>
      kept j (by unfold poolBase at lo hi; omega))).row, ?_⟩
    intro j xs item
    change (bank.values.take n)[j]? = some xs at item
    rw [List.getElem?_take] at item
    split at item
    · exact preserve 0 bank desc start j xs rfl item row decl
    contradiction
  | succ id =>
    have found : (bank::banks)[id+1]? = some source := lookup
    obtain ⟨desc, start, row, decl⟩ := rows.row _ _ found
    have := (List.getElem?_eq_some_iff.mp found).choose
    have := rows.limit
    refine ⟨desc, start, (row.keep (a := z) (fun j lo hi =>
      unchanged j (by unfold poolBase at lo hi; omega) (by omega))).row, ?_⟩
    exact fun j xs item => preserve _ _ _ _ j xs found item row decl

theorem Cells.popped
    (data : Cells e lengths storage st m)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (head : st.banks = bank::banks) (bound : k ≤ bank.values.length)
    (same : ∀ j, j < poolBase e.v+12 ∨ poolBase e.v+16 ≤ j → a j = m j)
    (count : readLE a 4 (poolBase e.v+12) = bank.values.length-k) :
    Cells e lengths storage
      {st with banks := {bank with values := bank.values.take (bank.values.length-k)}::banks} a := by
  have rows := data.rows
  have view : MoveBanks e.domain e.v m e.workspace e.width lengths storage st.banks := data.banks
  have fits := data.fits
  rw [head] at rows view fits
  have small : bank.values.length-k ≤ bank.values.length := Nat.le.intro (Nat.sub_add_cancel bound)
  have cursors := data.cursors
  have := cursors.small
  have := cursors.length
  have := space.cells
  have live : SameRegisters e.v e.workspace e.width a m :=
    fun j region => same j (by unfold poolBase; omega)
  refine ⟨?_, data.protected.trans (.keep live),
    popBanks entry space arena data.backing view rows fits small same count,
    data.clean, ?_, popRows rows small same count, data.backing,
    cursors.keep (fun j lo hi => same j (by unfold poolBase; omega))
      (fun j lo hi => same j (by unfold poolBase; omega))⟩
  · have := entry.top
    have := entry.high
    have := entry.machine
    have regs := data.regs
    refine ⟨⟨(read_same _ _ ?_).trans regs.fields.pool,
      (read_same _ _ ?_).trans regs.fields.shadow, (read_same _ _ ?_).trans regs.fields.pointer,
      (read_same _ _ ?_).trans regs.fields.size⟩,
      regs.view.keep live⟩
    all_goals intros; apply same; unfold poolBase; omega
  intro source mem xs live
  rcases List.mem_cons.mp mem with rfl | later
  · exact fits bank List.mem_cons_self xs (List.mem_of_mem_take live)
  exact fits source (List.mem_cons_of_mem _ later) xs live

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
