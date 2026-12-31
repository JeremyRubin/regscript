import WalkExecAllTapEntry
import WalkExecAllPushSlot
import ExecTapRing

/-! A fixed 32-byte bank cannot be the implicit variable-width bank.
  The ring holds the same bytes after the debit. Its arena may lie on
  either side of the SHA helper's scratch space. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl Verifier CSource.Charge

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b id src sel : UInt8} {args rest xs : Bytes} {work : Work}
  {calls : UInt32} {v w t u : Registers} {a m z : RAM} {s : Cpu} {st : State}
  {bank : ReleaseMachine.Bank} {d : ReleaseDirectory.Bank} {depth first p : Nat}

open ExtensionOp

private theorem WriteState.tapLayout
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (found : st.banks[id.toNat]? = some bank)
    (row : PushOp.Bank e.domain m (poolBase e.v+24 * id.toNat) lengths storage bank d first) :
    (d.width = 32 → lengths = 0) ∧ d.offset+d.capacity*d.stride ≤ storageBytes e.dir := by
  obtain ⟨desc, _, prior, decl⟩ := ready.cells.rows.row _ _ found
  have width := prior.row.width.symm.trans row.row.width
  have offset := prior.row.offset.symm.trans row.row.offset
  have size := prior.row.capacity.symm.trans row.row.capacity
  have step := prior.row.stride.symm.trans row.row.stride
  refine ⟨?_, by rw [← offset, ← size, ← step]; exact (ready.cells.rows.placement decl).extent⟩
  intro fixed
  have bad (nonzero : lengths ≠ 0) : False := by
    rw [(ready.cells.rows.side nonzero).1] at decl
    cases eq : id.toNat <;> rw [eq] at decl
    · cases decl
      exact (by decide : ¬ (520 : Nat) = 32) (width.trans fixed)
    contradiction
  exact Classical.byContradiction bad

theorem WriteState.tapShape
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (found : st.banks[id.toNat]? = some bank)
    (row : PushOp.Bank e.domain m (poolBase e.v+24 * id.toNat) lengths storage bank d first) :
    Extensions.TapPath.fixed32 bank ↔ d.width = 32 ∧ d.stride = 32 := by
  by_cases width : d.width = 32
  · have absent := (ready.tapLayout found row).1 width
    simp [Extensions.TapPath.fixed32, row.shape, PushOp.fixedWidth, absent, width]
  simp [Extensions.TapPath.fixed32, row.shape, width]

theorem BaseHandler.tapSiblings
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : TapCaller e w t v b m)
    (found : st.banks[id.toNat]? = some bank)
    (row : PushOp.Bank e.domain m (poolBase e.v+24 * id.toNat) lengths storage bank d first)
    (width : d.width = 32) (stride : d.stride = 32) (enough : depth ≤ bank.values.length) :
    Tap.Siblings e.domain (Tap.base v) (receipt v m (bodyCost work (Compute.path 128 depth 0)))
      (v 10) ⟨poolBase e.v+24 * id.toNat, poolBase e.v, storage, d.offset,d.capacity⟩
      first (bank.values.take depth) := by
  let paid := receipt v m (bodyCost work (Compute.path 128 depth 0))
  have entry := handler.ctrl.entry
  have := entry.high
  have := entry.top
  have := entry.machine
  have := entry.room
  have := handler.space.room
  have := caller.caller.inner.top.trans caller.caller.args.sp
  have := caller.frame.sp
  have := caller.frame.stack.top
  have := caller.machine
  have small := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).choose ready.cells.rows.limit
  have meter : ReadStep e.v paid m := fun i _ _ away =>
    receipt_outside _ _ _ i (by omega)
  have live := row.keep (a := paid) (fun i lo hi =>
    receipt_outside _ _ _ _ (by unfold poolBase at lo hi; omega))
  let probe := put v 12 (Tap.base v)
  have mach : probe 10 = e.v 10 := caller.machine
  have scratch : e.v 2-writerDepth ≤ probe 12 ∧ probe 12+16 ≤ e.v 2 := by
    change e.v 2-writerDepth ≤ Tap.base v ∧ Tap.base v+16 ≤ e.v 2
    unfold Tap.base
    omega
  have pool := ready.cells.banks meter.range.store (RangeWrites.refl e.v paid) mach scratch
  obtain ⟨zero, extent⟩ := ready.tapLayout found row
  rw [stride] at extent
  have stack := ready.cells.backing.stack
  have area (idx : Nat) (ok : idx < d.capacity) :
      storage+d.offset + idx*32+32 ≤ Tap.base v-720 ∨ Tap.base v+168 ≤ storage+d.offset + idx*32 := by
    unfold Tap.base
    omega
  have level : (bank.values.take depth).length ≤ d.capacity := by
    rw [List.length_take, Nat.min_eq_left enough]
    exact Nat.le_trans enough row.row.live
  refine ⟨⟨row.row.small, ?_, row.row.room, row.row.mapped, live.row.offset, live.row.capacity,
    ?_, by omega, ?_, pool.pointer, ?_, pool.room, ?_, pool.base, area⟩, row.row.cursor, level, ?_⟩
  · simp only [Tap.base, poolBase]; omega
  · unfold Tap.base; omega
  · exact fun i lo hi => entry.mapped i (by omega) (by omega)
  · simp only [Tap.base, poolBase]; omega
  · simp only
    exact fun i lo hi => pool.mapped i (by omega) (by omega)
  intro j ys item
  have bound := (List.getElem?_eq_some_iff.mp item).choose
  rw [List.length_take] at bound
  rw [List.getElem?_take_of_lt (by omega)] at item
  obtain ⟨_, _, cells⟩ := pool.cells _ _ found
  have valid := Deque.index_lt (off := j) row.row.cursor
    (Nat.le_trans (Nat.le_of_lt (List.getElem?_eq_some_iff.mp item).choose) row.row.live)
  have away := area _ valid
  have stored := live.values cells item
  cases stored with
  | table present => exact (present (zero width)).elim
  | prefixed _ varies => exact (varies (stride.trans width.symm)).elim
  | fixed _ _ size input =>
    simp only [SourceOp.slotPtr, stride] at input
    simp only [Tap.Ring.ptr]
    refine ⟨size.symm.trans width, input, ?_⟩
    rcases away with lo | hi
    · exact .inl lo
    exact .inr (Nat.le_trans (Nat.add_le_add_left (by decide : 33 ≤ 168) _) hi)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
