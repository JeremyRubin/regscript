import WalkExecAllArgBankState

/-! The call header and each argument leave bank rows and live slots
  intact. Cursors change separately from the bank contents. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch Verifier BatchId CSource.Charge

variable {e : Main} {m a z : RAM} {w t u : Registers} {s : Cpu}
  {lengths storage slots p len pc fuel remaining selector n src index first j : Nat}
  {id arity b : UInt8} {work : Work} {calls : UInt32} {st next : State}
  {bs tail rest xs : Bytes} {bank : ReleaseMachine.Bank} {shape : ReleaseDirectory.Bank}
  {l : Site} {reader take writePC cell helper cursor : Nat}

private theorem ArgBanks.stable
    (data : ArgBanks e lengths storage st m)
    {depth : Nat} (bound : depth ≤ execStackDepth)
    (away : e.workspace+(3080+15*e.width) ≤ e.v 2-depth ∨ e.v 2+22576 ≤ e.workspace)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (payload : ∀ i, (i < e.v 2-depth ∨ e.v 2+22576 ≤ i) →
      (i < e.v 10 ∨ e.v 10+352 ≤ i) →
      (i < e.workspace+16 ∨ e.workspace+1066 ≤ i) →
      (i < e.workspace+3080 ∨ e.workspace+3080+15*e.width ≤ i) → a i = m i)
    (decl : (residentBanks e.dir.banks)[index]? = some shape)
    (valid : j < shape.capacity) (i : Nat) (byte : PushOp.SlotByte shape lengths storage j i) :
    a i = m i := by
  rcases byte with slot | ⟨side,lo,hi⟩
  · obtain ⟨low,high⟩ := (data.rows.placement decl).slot (storage := storage) valid
    have := data.backing.stack
    have := data.backing.machine
    have := data.backing.workspace
    exact payload i (by omega) (by omega) (by omega) (by omega)
  obtain ⟨empty,ptr⟩ := data.rows.side side
  rw [empty] at decl
  have cap : shape.capacity = 1000 := by
    cases index with
    | zero => cases decl; rfl
    | succ => contradiction
  have machine := arena.safe.2
  unfold workspaceSize at machine
  exact payload i (by omega) (by omega) (by omega) (by omega)

theorem ArgBanks.transfer
    (data : ArgBanks e lengths storage st m)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    {depth : Nat} (bound : depth ≤ execStackDepth)
    (away : e.workspace+(3080+15*e.width) ≤ e.v 2-depth ∨ e.v 2+22576 ≤ e.workspace)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (records : ∀ i, poolBase e.v ≤ i → i < poolBase e.v+1592 → a i = m i)
    (pointer : ∀ i, e.v 10+344 ≤ i → i < e.v 10+352 → a i = m i)
    (payload : ∀ i, (i < e.v 2-depth ∨ e.v 2+22576 ≤ i) →
      (i < e.v 10 ∨ e.v 10+352 ≤ i) →
      (i < e.workspace+16 ∨ e.workspace+1066 ≤ i) →
      (i < e.workspace+3080 ∨ e.workspace+3080+15*e.width ≤ i) → a i = m i)
    (same : next.banks = st.banks)
    (cursors : CursorRows e.v a e.workspace e.dir.cursorBanks next.ages) :
    ArgBanks e lengths storage next a := by
  have := data.rows.limit
  refine ⟨?_,?_,data.backing,?_,cursors⟩
  · rw [same]
    intro _ stored z t more machine scratch
    have later := more.store.trans stored
    -- Reapply the later stores to the original RAM. The two results
    -- can differ only at bytes that the argument itself changed.
    let r := fun i => if z i = a i then m i else z i
    have fromOld : StoreWrites e.v e.workspace e.width r m := by
      intro i sp pos fee flags headers payload
      exact if_pos (later i sp pos fee flags headers payload)
    have delta (i : Nat) (h : a i = m i) : z i = r i := by
      unfold r
      split
      · exact (by assumption : z i = a i).trans h
      rfl
    have rows := data.rows.stored entry arena fromOld
    have old := data.banks fromOld (RangeWrites.refl e.v r) machine scratch
    refine ⟨(read_same _ _ ?_).trans old.pointer, old.room, old.mapped,
      (read_same _ _ ?_).trans old.count, old.bound,
      (read_same _ _ ?_).trans old.table, (read_same _ _ ?_).trans old.base, ?_⟩
    · exact fun i lo hi => delta i (pointer i (by omega) (by omega))
    · exact fun i lo hi => delta i (records i (by omega) (by omega))
    · exact fun i lo hi => delta i (records i (by omega) (by omega))
    · exact fun i lo hi => delta i (records i (by omega) (by omega))
    intro idx bank found
    obtain ⟨b,first,row,decl⟩ := rows.row idx bank found
    obtain ⟨_,_,cells⟩ := old.cells idx bank found
    have := (List.getElem?_eq_some_iff.mp found).choose
    refine ⟨b,first,(row.keep (fun i lo hi => delta i (records i (by omega) (by omega)))).row,?_⟩
    intro j xs live
    have fits := data.fits bank (List.mem_of_getElem? found) xs (List.mem_of_getElem? live)
    rw [row.shape] at fits
    have valid := SourceOp.wrapped.small row.row.cursor
      (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp live).choose row.row.live)
    exact row.keepStored fits (row.values cells live)
      (fun i slot => delta i (data.stable bound away arena payload decl valid i slot))
  · rw [same]
    refine { data.rows with row := ?_ }
    intro idx bank found
    obtain ⟨b,first,row,decl⟩ := data.rows.row idx bank found
    have := (List.getElem?_eq_some_iff.mp found).choose
    exact ⟨b,first,row.keep (fun i lo hi => records i (by omega) (by omega)),decl⟩
  rw [same]
  exact data.fits

theorem ArgBanks.keep
    (data : ArgBanks e lengths storage st m)
    (visit : Writer e.v w) (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (writes : ArgWrites e.v w e.workspace e.width a m)
    (same : next.banks = st.banks)
    (cursors : CursorRows e.v a e.workspace e.dir.cursorBanks next.ages) :
    ArgBanks e lengths storage next a := by
  have := visit.low
  have := visit.stack
  refine data.transfer entry (depth := 4016) (by decide) space.away arena ?_ ?_ ?_ same cursors
  · intro i lo hi
    unfold poolBase at lo hi
    exact writes.localByte visit entry space.toRegisterSpace i (by omega) (by omega)
      (by omega) (by omega) (by omega)
  · exact fun i lo hi => writes.machineByte visit entry space i (by omega) hi (by omega)
  exact fun i sp machine lengths slots =>
    writes i (by omega) (by omega) (by omega) (by omega) (by omega) lengths slots

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
