import WalkExecAllBankMemory
import WalkExecAllBankIndices

/-! Relate a bank's new logical order to physical slots. A value
  comes either from the copied span or from a live slot whose bytes
  and length were unchanged. Future register writes preserve both. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {m a z : RAM} {lengths storage slots id first next i j p : Nat}
  {b c : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {change : Option (Nat × Bytes)} {values : List Bytes} {st : State} {xs : Bytes}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}

theorem BankMemory.fits
    (memory : BankMemory e id lengths storage b change a m)
    (data : Cells e lengths storage st m) (found : st.banks[id]? = some bank)
    (row : PushOp.Bank e.domain m (poolBase e.v+24 * id) lengths storage bank b first)
    (indices : BankIndices bank.values values first next b.capacity change) :
    ∀ source ∈ st.banks.set id {bank with values},
      ∀ ys ∈ source.values, ys.length ≤ source.shape.width := by
  intro source mem ys item
  obtain ⟨idx, lookup⟩ := List.mem_iff_getElem?.mp mem
  by_cases selected : id = idx
  · subst idx
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).choose] at lookup
    cases lookup
    obtain ⟨j, present⟩ := List.mem_iff_getElem?.mp item
    rcases indices j ys present with copy | ⟨_, _, old, _⟩
    · change ys.length ≤ bank.shape.width
      rw [row.shape]
      exact (memory.installed _ _ copy).2.1.1
    exact data.fits _ (List.mem_of_getElem? found) ys (List.mem_of_getElem? old)
  rw [List.getElem?_set_ne selected] at lookup
  exact data.fits _ (List.mem_of_getElem? lookup) ys item

theorem BankMemory.moveBanks
    (memory : BankMemory e id lengths storage b change a m)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (data : Cells e lengths storage st m) (found : st.banks[id]? = some bank)
    (decl : (residentBanks e.dir.banks)[id]? = some b)
    (row : PushOp.Bank e.domain m (poolBase e.v+24 * id) lengths storage bank b first)
    (indices : BankIndices bank.values values first next b.capacity change)
    (head : readLE a 4 (poolBase e.v+24 * id+8) = next)
    (updated : PushRows e.domain e.v a e.workspace lengths storage e.dir
      (st.banks.set id {bank with values})) :
    MoveBanks e.domain e.v a e.workspace e.width lengths storage
      (st.banks.set id {bank with values}) := by
  intro later stored z t more machine scratch
  have entry := handler.ctrl.entry
  have writes := more.store.trans stored
  have old := data.banks (RangeWrites.refl e.v m).store (RangeWrites.refl e.v m) machine scratch
  have small := (List.getElem?_eq_some_iff.mp found).choose
  have := data.rows.limit
  have := entry.top
  have := entry.machine
  have := entry.high
  obtain ⟨stack, gap⟩ := handler.arena.safe
  unfold workspaceSize at stack gap
  have kept (k : Nat) (region : (e.v 2+8184 ≤ k ∧ k < e.v 2+9776) ∨
      (e.v 10+344 ≤ k ∧ k < e.v 10+352)) : z k = a k :=
    writes k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have fixed (k : Nat) (lo : poolBase e.v+1536 ≤ k) (hi : k < poolBase e.v+1592) : z k = m k := by
    unfold poolBase at lo hi
    exact (kept k (by omega)).trans (memory.control.stack k (by omega) (by omega) (by omega))
  refine ⟨(read_same _ _ ?_).trans old.pointer, old.room, old.mapped,
    (read_same _ _ ?_).trans (old.count.trans (List.length_set ..).symm),
    updated.limit, (read_same _ _ ?_).trans old.table,
    (read_same _ _ ?_).trans old.base, ?_⟩
  · exact fun k lo hi => (kept k (by omega)).trans (memory.control.machine k (by omega) (by omega))
  · exact fun k lo hi => fixed k (by omega) (by omega)
  · exact fun k lo hi => fixed k (by omega) (by omega)
  · exact fun k lo hi => fixed k (by omega) (by omega)
  have stable {idx j : Nat} {c : ReleaseDirectory.Bank}
      (item : (residentBanks e.dir.banks)[idx]? = some c) (inside : j < c.capacity)
      (k : Nat) (byte : PushOp.SlotByte c lengths storage j k) :
      z k = a k ∧ (k < e.v 2-execStackDepth ∨ e.v 2+22576 ≤ k) := by
    have far := bankSlotOutside data handler.space handler.arena item inside byte
    exact ⟨writes k (by omega) (by omega) (by omega) (by omega) far.2.2.1 far.2.2.2, far.1⟩
  have preserve {idx start j : Nat} {src : ReleaseMachine.Bank}
      {c : ReleaseDirectory.Bank} {ys : Bytes} (lookup : st.banks[idx]? = some src)
      (item : src.values[j]? = some ys)
      (current : PushOp.Bank e.domain m (poolBase e.v+24 * idx) lengths storage src c start)
      (desc : (residentBanks e.dir.banks)[idx]? = some c)
      (apart : ∀ i xs, change = some (i, xs) → i < b.capacity →
        ∀ k, PushOp.SlotByte c lengths storage (Deque.index start j c.capacity) k →
          ¬ PushOp.SlotByte b lengths storage i k) :
      let slot := Deque.index start j c.capacity
      SourceOp.Stored e.domain z (t 10) (t 12) lengths slot (SourceOp.slotPtr storage c slot) c ys := by
    obtain ⟨_, _, cells⟩ := old.cells _ _ lookup
    have size := data.fits src (List.mem_of_getElem? lookup) ys (List.mem_of_getElem? item)
    rw [current.shape] at size
    have valid := SourceOp.wrapped.small current.row.cursor
      (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp item).choose current.row.live)
    apply current.keepStored size (current.values cells item)
    intro k byte
    obtain ⟨now, outside⟩ := stable desc valid k byte
    exact now.trans (memory.stable k outside fun i xs eq =>
      apart i xs eq (memory.installed i xs eq).1 k byte)
  intro idx src lookup
  by_cases selected : id = idx
  · subst idx
    have post := lookup
    rw [List.getElem?_set_self small] at lookup
    cases lookup
    obtain ⟨desc, front, after, declared⟩ := updated.row _ _ post
    have shape := Option.some.inj (declared.symm.trans decl)
    have start := after.row.start.symm.trans head
    subst desc front
    refine ⟨b, next, (after.keep (a := z) (fun k lo hi =>
      kept k (by unfold poolBase at lo hi; omega))).row, ?_⟩
    intro j ys item
    rcases indices j ys item with copy | ⟨away, oldIdx, prior, same⟩
    · obtain ⟨valid, ok, tmp, p, input, wrote⟩ := memory.installed _ _ copy
      exact row.insert valid ok
        (pushArea handler.arena data.backing data.rows decl valid machine scratch) input
        (fun k byte => (stable decl valid k byte).1.trans (wrote k byte))
    dsimp only
    rw [← same]
    apply preserve found prior row decl
    intro i xs eq valid k byte
    have live := SourceOp.wrapped.small row.row.cursor
      (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp prior).choose row.row.live)
    apply row.otherSlot valid live _ byte
    intro hit
    exact away xs (by rw [← same, ← hit]; exact eq)
  rw [List.getElem?_set_ne selected] at lookup
  obtain ⟨c, front, current, other⟩ := data.rows.row _ _ lookup
  have := (List.getElem?_eq_some_iff.mp lookup).choose
  refine ⟨c, front, (current.keep (a := z) ?_).row, ?_⟩
  · intro k lo hi
    exact (kept k (by unfold poolBase at lo hi; omega)).trans
      (memory.rows k (by omega) (by omega) (by omega))
  intro j ys item
  apply preserve lookup item current other
  intro i xs eq valid k byte
  have live := SourceOp.wrapped.small current.row.cursor
    (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp item).choose current.row.live)
  exact data.rows.apart decl other selected valid live byte

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
