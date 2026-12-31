import ExecSegmentPluralMemory
import WalkExecAllBaseSource
import WalkExecAllPushSlot

/-! A descriptor may hold the current ordinal inside the machine.
  Sources avoid the meter and all stack writes below the shadow payloads.
  Bank slots and side lengths also survive changes to the first row's count. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

open Verifier

variable {e : Main} {m a : RAM} {v : Registers} {st : State}
  {lengths storage slots policy take reader writer cell p len : Nat}
  {site : BatchId.Site} {sites : BaseSites} {xs : Bytes}

def SegmentValid (e : Main) (p len : Nat) :=
  (p+len ≤ e.v 2-execStackDepth ∨ e.v 2+10590 ≤ p) ∧ SourceOp.MeterClear (e.v 10) p len

theorem SegmentValid.keep (valid : SegmentValid e p len)
    (same : ∀ k, (k < e.v 2-execStackDepth ∨ e.v 2+10590 ≤ k) →
      (k < e.v 10+16 ∨ e.v 10+24 ≤ k) → a k = m k) :
    ∀ k, p ≤ k → k < p+len → a k = m k := by
  unfold SegmentValid SourceOp.MeterClear at valid
  exact fun k lo hi => same k (by omega) (by omega)

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

theorem BaseHandler.segmentMapped (k : Nat)
    (lo : e.v 2-writerDepth ≤ k) (hi : k < e.v 2) : e.domain k := by
  have := handler.space.room
  by_cases low : k < e.v 2-4000
  · exact handler.space.mapped k (by omega) (by omega)
  exact handler.ctrl.entry.stack k (by omega) (by omega)

theorem BaseHandler.segmentValid (cells : Cells e lengths storage st m)
    (pointer : SourcePointer e m lengths storage st xs p)
    (clear : SourceOp.MeterClear (e.v 10) p xs.length) : SegmentValid e p xs.length :=
  ⟨pointer.outsideFrame cells handler.ctrl.entry handler.space handler.rom, clear⟩

private theorem BaseHandler.firstRow (cells : Cells e lengths storage st m)
    (view : SourceOp.Banks e.domain m v (poolBase e.v) lengths storage st.banks)
    (machine : v 10 = e.v 10)
    (below : e.v 2-writerDepth ≤ SegmentOp.bottom v) (top : v 2 ≤ v 12)
    (scratch : e.v 2-writerDepth ≤ v 12 ∧ v 12+1024 ≤ e.v 2)
    (bank : ReleaseMachine.Bank) (found : st.banks[0]? = some bank) :
    ∃ b first, SegmentOp.FirstRow e.domain v m (poolBase e.v) lengths storage bank b first
      (SegmentValid e) := by
  obtain ⟨b, first, data, decl⟩ := cells.rows.row 0 bank found
  obtain ⟨_, _, old⟩ := view.cells 0 bank found
  refine ⟨b, first, data.row, ?_⟩
  intro a writes f xs live
  let i := Deque.index first f b.capacity
  have inside : i < b.capacity := SourceOp.wrapped.small data.row.cursor
    (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp live).choose data.row.live)
  have fits := cells.fits bank (List.mem_of_getElem? found) xs (List.mem_of_getElem? live)
  rw [data.shape] at fits
  have small := cells.bounded bank (List.mem_of_getElem? found) xs (List.mem_of_getElem? live)
  have stored := data.values old live
  obtain ⟨lo, hi⟩ := (cells.rows.placement decl).slot (storage := storage) inside
  have stack := cells.backing.stack
  have := handler.space.room
  unfold SegmentOp.bottom at below
  refine ⟨data.keepStored fits stored ?_, small, ?_, ?_⟩
  · intro k byte
    unfold poolBase at writes
    rcases byte with payload | ⟨side, l, h⟩
    · change SourceOp.slotPtr storage b i ≤ k ∧ k < SourceOp.slotPtr storage b i + b.stride at payload
      exact writes k (by omega) (by omega) (by unfold SegmentOp.bottom; omega)
    obtain ⟨empty, ptr⟩ := cells.rows.side side
    have cap : b.capacity = 1000 := by rw [empty] at decl; cases decl; rfl
    have := handler.gap
    have := handler.arena.headerSize
    change lengths + 2 * i ≤ k at l
    change k < lengths + 2 * i + 2 at h
    exact writes k (by omega) (by omega) (by unfold SegmentOp.bottom; omega)
  · have bound := data.slotBound (i := i) (xs := xs) fits
    change SourceOp.payloadPtr b lengths (SourceOp.slotPtr storage b i) + xs.length ≤
      e.v 2-execStackDepth ∨ e.v 2+10590 ≤ SourceOp.payloadPtr b lengths (SourceOp.slotPtr storage b i)
    have lower : SourceOp.slotPtr storage b i ≤
        SourceOp.payloadPtr b lengths (SourceOp.slotPtr storage b i) := by
      unfold SourceOp.payloadPtr
      split <;> omega
    dsimp only at bound
    omega
  rw [← machine]
  exact stored.span.2.2

theorem BaseHandler.pluralInput (cells : Cells e lengths storage st m)
    (machine : v 10 = e.v 10) (above : v 2 ≤ v 12)
    (below : e.v 2-writerDepth ≤ SegmentOp.bottom v)
    (scratch : e.v 2-writerDepth ≤ v 12 ∧ v 12+1024 ≤ e.v 2) :
    SegmentOp.PluralInput e.domain v m (poolBase e.v) lengths storage st.banks (SegmentValid e) := by
  have entry := handler.ctrl.entry
  have := entry.machine
  have := entry.room
  have := handler.space.room
  have same := RangeWrites.refl e.v m
  have view := cells.banks same.store same machine (And.intro scratch.1 (by omega))
  refine ⟨view, by unfold poolBase; omega, ?_, by omega, above, by unfold poolBase; omega, ?_,
    handler.firstRow cells view machine below above scratch⟩
  · exact fun k lo hi => entry.mapped k (by omega) (by omega)
  exact fun k lo hi => handler.segmentMapped k (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
