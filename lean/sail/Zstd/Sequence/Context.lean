import Zstd.Sequence.Layout

/-! The cursor always names a suffix of the original block input.
    Keeping the entire input unchanged permits both later calls to
    reload the original mode byte, even after consuming that byte. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {domain : Nat → Prop} {u r : Registers} {m a z : RAM} {s : Cpu}
  {setup : TableSetup u m} {input rest : ByteArray} {work index fuel : Nat}

theorem Stable.next (old : Stable u m work a setup) (dst : Destination u r work index)
    (selected : index < 3) (keep : Table.Kept r a z) : Stable u m work z setup := by
  have := tableBounds selected
  rw [Table.Kept,dst.stack,dst.data,Table.logAddress,dst.state,dst.kind,dst.table] at keep
  intro i stack cursor log table
  exact (keep i stack (by omega) (by omega) (by omega)).trans (old i stack cursor log table)

theorem Stable.original (stable : Stable u m work a setup) (h : Region domain u m work)
    (i : Nat) (hi : u 11 ≤ i) (lo : i < u 11+u 12) : a i = m i := by
  have := h.input.top
  have := h.frame
  have := h.data
  have := h.separate
  exact (stable i (.inr (by omega)) (.inr (by omega)) (.inr (by omega)) (by omega)).trans
    (setup.outside h.input.space i (.inr (by omega)))

theorem Stable.mode (stable : Stable u m work a setup) (h : Region domain u m work)
    (present : setup.offset < u 12) :
    readLE a 1 (u 11+setup.offset) = readLE m 1 (u 11+setup.offset) := by
  exact read_same _ _ (fun i lo hi => stable.original h i (by omega) (by omega))

theorem Region.start (h : Region domain u m work) (present : modeIndex u m < u 12) : Cursor u (tableRAM u m) (llInput u m) := by
  obtain ⟨ptr,len⟩ := tableRAM.input h.input present
  have pos : u 11+u 12-(llInput u m).size = symbolPtr u m := by
    rw [llInput.size,symbolPtr,symbolLeft]; omega
  refine ⟨by rw [llInput.size,symbolLeft]; omega,ptr.trans pos.symm,?_,?_⟩
  · rw [llInput.size]; exact len
  intro i hi
  have same : Stable u m work (tableRAM u m) := fun _ _ _ _ _ => rfl
  rw [pos,llInput.byte u m i hi]
  rw [llInput.size,symbolLeft] at hi
  rw [same.original h _ (by unfold symbolPtr; omega) (by unfold symbolPtr; omega)]

theorem Destination.source (dst : Destination u r work index) (cur : Cursor u a input) :
    Table.source r a = u 11+u 12 - input.size := by rw [Table.source,dst.data]; exact cur.ptr

theorem Destination.site (dst : Destination u r work index) (h : Region domain u m work)
    (selected : index < 3) (stable : Stable u m work a setup) (cur : Cursor u a input)
    (hit : Link.AtPC text domain s fuel 8697 r a) : Table.Site domain r a input := by
  have := tableBounds selected
  have := h.room
  have := h.below
  have := h.above
  have := h.data
  have := h.dest
  have := h.separate
  have := h.input.range
  have := h.input.top
  have := h.frame
  have := cur.bound
  have := dst.stack
  have := dst.data
  have := dst.state
  have := dst.table
  have := dst.source cur
  refine ⟨?_,by rw [dst.kind]; exact selected,by omega,by rw [dst.stack]; exact h.stack,?_,
    by omega,by omega,?_,by omega,by rw [dst.state]; exact h.header,?_,by omega,?_,
    by rw [dst.kind]; omega,by omega,?_,by omega,?_,by rw [dst.kind]; omega,?_⟩
  · intro i
    by_cases physical : 0 < i ∧ i < 32
    · obtain ⟨_,_,ready,_⟩ := hit
      obtain ⟨word,val,_⟩ := ready.gprs ⟨i-1,by omega⟩
      change word.toNat = r (i-1+1) at val
      rw [Nat.sub_add_cancel physical.1] at val
      rw [← val]; exact word.isLt
    rw [dst.kept i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)]
    exact h.input.fits i
  · refine ⟨h.rom.mapped,?_⟩
    intro i hi
    rw [stable _ (.inl (by omega)) (.inl (by omega)) (.inl (by omega)) (.inl (by omega)),
      setup.outside h.input.space _ (.inl (by omega))]
    exact h.rom.bytes i hi
  · exact fun i lo hi => h.input.mapped i (by omega) (by omega)
  · rw [dst.state]
    refine (read_same _ _ ?_).trans h.fresh
    intro i lo hi
    exact (stable i (.inr (by omega)) (.inr (by omega)) (.inr (by omega)) (.inl (by omega))).trans
      (setup.outside h.input.space i (.inr (by omega)))
  · rw [dst.kind]
    exact fun i lo hi => h.table i (by omega) (by omega)
  · rw [dst.data]; exact cur.len
  · exact fun i lo hi => h.input.source i (by omega) (by omega)
  rw [dst.source cur]; exact cur.bytes

theorem Cursor.next (cur : Cursor u a input) (h : Region domain u m work)
    (before : Stable u m work a setup) (after : Stable u m work z setup)
    (dst : Destination u r work index)
    (bound : rest.size ≤ input.size) (tail : rest = input.extract (input.size-rest.size) input.size)
    (next : readLE z 8 (r 11) = Table.source r a + input.size - rest.size)
    (len : readLE z 8 (r 11+8) = rest.size) : Cursor u z rest := by
  have := cur.bound
  rw [dst.data,dst.source cur] at next
  rw [dst.data] at len
  refine ⟨by omega,by omega,len,?_⟩
  intro i hi
  have ix : input.size-rest.size + i < input.size := by omega
  have val : Zstd.byteAt rest i = Zstd.byteAt input (input.size-rest.size + i) := by
    conv => lhs; rw [tail]
    rw [Zstd.byteAt,Zstd.byteAt,getElem?_pos (input.extract (input.size-rest.size) input.size) i (by rw [ByteArray.size_extract]; omega),
      ByteArray.getElem_extract,getElem?_pos input _ ix]
  rw [val,← cur.bytes _ ix,after.original h _ (by omega) (by omega),
    before.original h _ (by omega) (by omega),
    show u 11+u 12 - input.size+(input.size-rest.size + i) = u 11+u 12-rest.size + i by omega]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
