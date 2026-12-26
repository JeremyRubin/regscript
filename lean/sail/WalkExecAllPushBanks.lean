import WalkExecAllPushArea
import WalkExecAllPushUpdated

/-! A successful push makes the new value available to future source
  reads, while preserving every previous value in all banks. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open SourceOp PushOp

variable {e : Main} {slots lengths storage first ptr : Nat} {m : RAM} {u : Registers}
  {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {b : ReleaseDirectory.Bank} {xs : List UInt8}

theorem pushBanks
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (backing : BankBacking e.domain e.v e.owner e.dir (e.caller 11) e.program.length
      e.addr e.bytes.length e.workspace e.width storage)
    (sp : e.v 2-writerDepth ≤ u 2 ∧ u 2 ≤ e.v 2)
    (view : MoveBanks e.domain e.v m e.workspace e.width lengths storage (bank::banks))
    (rows : PushRows e.domain e.v m e.workspace lengths storage e.dir (bank::banks))
    (decl : (residentBanks e.dir.banks)[0]? = some b)
    (data : PushOp.Bank e.domain m (poolBase e.v) lengths storage bank b first)
    (fits : ∀ source ∈ bank::banks, ∀ ys ∈ source.values, ys.length ≤ source.shape.width)
    (permitted : PushOp.Permitted bank xs) :
    let i := Deque.index first bank.values.length b.capacity
    let dest := slotPtr storage b i
    PushProtected e lengths i dest xs.length b →
    Borrow e.domain (PushOp.lengthRAM (PushOp.saved u m) b lengths i dest xs.length) ptr xs →
    MoveBanks e.domain e.v (PushOp.written u m (poolBase e.v) lengths storage ptr xs bank b first)
      e.workspace e.width lengths storage ({bank with values := bank.values ++ [xs]}::banks) := by
  intro i dest safe borrowed z stored a t more machine scratch
  let copy := PushOp.copied (PushOp.saved u m) b lengths i dest ptr xs.length
  have writes : StoreWrites e.v e.workspace e.width a
      (PushOp.increment copy (poolBase e.v) bank.values.length) := more.store.trans stored
  have old := view (RangeWrites.refl e.v m).store (RangeWrites.refl e.v m) machine scratch
  have free : bank.values.length < b.capacity := data.capacity ▸ permitted.1
  have valid : i < b.capacity := wrapped.small data.row.cursor free
  have ok := data.accepts.mp permitted.2
  have := entry.top
  have := entry.machine
  have := entry.high
  have := space.room
  obtain ⟨stack, gap⟩ := arena.safe
  unfold workspaceSize at stack gap
  have kept (k : Nat) (region : (e.v 2+8184 ≤ k ∧ k < e.v 2+9776) ∨
      (e.v 10+344 ≤ k ∧ k < e.v 10+352)) :
      a k = PushOp.increment copy (poolBase e.v) bank.values.length k :=
    writes k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have same (k : Nat) (region : (e.v 2+8184 ≤ k ∧ k < e.v 2+9776) ∨
      (e.v 10+344 ≤ k ∧ k < e.v 10+352))
      (away : k < e.v 2+8196 ∨ e.v 2+8200 ≤ k) : a k = m k := by
    rw [kept k region, PushOp.increment, store_outside _ _ _ _ _ (by unfold poolBase; omega)]
    have outside : PushOp.Outside b lengths i dest xs.length k := by
      rcases region with inside | inside
      · exact safe.stack k (by omega) (by omega)
      exact safe.machine k (by omega) (by omega)
    exact (PushOp.copied.keep outside).trans (PushOp.saved.keep (by omega) (by omega))
  refine ⟨(read_same _ _ ?_).trans old.pointer, old.room, old.mapped,
    (read_same _ _ ?_).trans old.count, old.bound, (read_same _ _ ?_).trans old.table,
    (read_same _ _ ?_).trans old.base, ?_⟩
  · intro k lo hi
    exact same k (by omega) (by omega)
  · intro k lo hi
    unfold poolBase at lo hi
    exact same k (by omega) (by omega)
  · intro k lo hi
    unfold poolBase at lo hi
    exact same k (by omega) (by omega)
  · intro k lo hi
    unfold poolBase at lo hi
    exact same k (by omega) (by omega)
  have preserve (id : Nat) (source : ReleaseMachine.Bank) (desc : ReleaseDirectory.Bank)
      (start j : Nat) (ys : List UInt8) (lookup : (bank::banks)[id]? = some source)
      (item : source.values[j]? = some ys)
      (row : PushOp.Bank e.domain m (poolBase e.v+24 * id) lengths storage source desc start)
      (declaration : (residentBanks e.dir.banks)[id]? = some desc)
      (apart : ∀ k, SlotByte desc lengths storage (Deque.index start j desc.capacity) k →
        ¬SlotByte b lengths storage i k) :
      let index := Deque.index start j desc.capacity
      Stored e.domain a (t 10) (t 12) lengths index (slotPtr storage desc index) desc ys := by
    obtain ⟨_, _, cells⟩ := old.cells id source lookup
    have size := fits source (List.mem_of_getElem? lookup) ys (List.mem_of_getElem? item)
    rw [row.shape] at size
    apply row.keepStored size (row.values cells item)
    intro k byte
    have within := wrapped.small row.row.cursor
      (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp item).choose row.row.live)
    obtain ⟨now, orig⟩ := pushSlotKept space arena backing sp rows declaration within writes k byte
    exact now.trans ((PushOp.copied.keep (data.outside ok.1 (apart k byte))).trans orig)
  intro id source lookup
  cases id with
  | zero =>
    cases lookup
    have next : PushOp.Bank e.domain (PushOp.increment copy (poolBase e.v) bank.values.length)
        (poolBase e.v) lengths storage {bank with values := bank.values ++ [xs]} b first :=
      PushRows.head data free (fun k lo hi =>
        safe.copiedRows sp space.room k lo (by unfold poolBase at hi; omega)) xs
    refine ⟨b, first, (next.keep (a := a) (fun k lo hi =>
      kept k (.inl ⟨lo, by unfold poolBase at hi; omega⟩))).row, ?_⟩
    intro j ys item
    change (bank.values ++ [xs])[j]? = some ys at item
    by_cases live : j < bank.values.length
    · rw [List.getElem?_append_left live] at item
      exact preserve 0 bank b first j ys rfl item data decl (fun _ byte => data.oldByte free live byte)
    rw [List.getElem?_append_right (Nat.le_of_not_gt live)] at item
    have idx := (List.getElem?_eq_some_iff.mp item).choose
    rw [List.length_singleton] at idx
    have eq : j = bank.values.length := by omega
    subst j
    rw [Nat.sub_self] at item
    cases item
    exact data.insert valid ok (pushArea arena backing rows decl valid machine scratch)
      borrowed (fun k byte => (pushSlotKept space arena backing sp rows decl valid writes k byte).1)
  | succ id =>
    have found : (bank::banks)[id+1]? = some source := lookup
    obtain ⟨c, next, row, other⟩ := rows.row _ _ found
    have small := (List.getElem?_eq_some_iff.mp found).choose
    have := rows.limit
    refine ⟨c, next, (row.keep (a := a) (fun k lo hi =>
      same k (by unfold poolBase at lo hi; omega) (by unfold poolBase at lo hi; omega))).row, ?_⟩
    intro j ys live
    apply preserve _ _ _ _ _ _ found live row other
    intro k byte
    have zero := rows.solo (by omega)
    obtain ⟨d, _, witness, sorted⟩ := rows.sorted decl _ _ (by omega) found
    have eq : d.offset = c.offset := witness.row.offset.symm.trans row.row.offset
    rw [eq] at sorted
    rw [zero] at byte ⊢
    exact byte.later valid sorted

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
