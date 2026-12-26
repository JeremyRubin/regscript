import Zstd.Huffman.EmitAdvancePartState

/-! The two reservations preserve the code table, input bytes and
    bit cursor. Advancing changes only the index and availability. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v r w : Registers} {m a : RAM} {s : Cpu}
  {ptr idx total segment available left n fuel : Nat}
  {work log base next : Nat} {lookup : Nat → Option Zstd.Code}
  {input old output : ByteArray}

theorem takeRAM.outside (m : RAM) (ptr total available n i : Nat)
    (low : i < ptr+12 ∨ ptr+16 ≤ i) (high : i < ptr+88 ∨ ptr+92 ≤ i) :
    takeRAM m ptr total available n i = m i := by
  rw [takeRAM,store_outside _ _ _ _ _ (by omega),store_outside _ _ _ _ _ (by omega)]

theorem advanceRAM.outside (m : RAM) (ptr idx total segment available i : Nat)
    (index : i < ptr+80 ∨ ptr+84 ≤ i) (high : i < ptr+88 ∨ ptr+92 ≤ i) :
    advanceRAM m ptr idx total segment available i = m i := by
  rw [advanceRAM]
  split
  · rw [store_outside _ _ _ _ _ (by omega),store_outside _ _ _ _ _ (by omega)]
  rfl

theorem Cursor.fields (cur : Cursor domain m ptr idx total segment available left) :
    let b := advanceRAM m ptr idx total segment available
    readLE b 4 (ptr+80) = (if available = 0 then idx+1 else idx) ∧
    readLE b 4 (ptr+12) = total ∧ readLE b 4 (ptr+84) = segment ∧
    readLE b 4 (ptr+88) = nextAvailable total segment available ∧
    readLE b 4 (ptr+16 * idx+24) = left := by
  intro b
  have := cur.valid
  have := cur.bound
  have keep (i : Nat) := advanceRAM.outside m ptr idx total segment available i
  refine ⟨?_,(read_same _ _ fun i lo hi => keep i (by omega) (by omega)).trans cur.count,
    (read_same _ _ fun i lo hi => keep i (by omega) (by omega)).trans cur.length,?_,
    (read_same _ _ fun i lo hi => keep i (by omega) (by omega)).trans cur.residual⟩
  · unfold b advanceRAM
    split
    · exact (read_same _ _ fun i lo hi =>
        store_outside _ 4 (ptr+88) (min segment total) i (by omega)).trans
          (read_store _ _ _ _ (by omega))
    exact cur.index
  unfold b advanceRAM nextAvailable
  split
  · exact read_store _ _ _ _ (by omega)
  exact cur.capacity

theorem PartSpace.reserve (h : PartSpace domain u m work base input idx left n)
    (table : CodeTable domain m (u 18) work lookup log)
    (cur : Cursor domain m (u 9) idx total segment available left)
    (ok : n ≤ available) (ready : Dispatched u v idx n left) :
    let b := takeRAM m (u 9) total available n
    CodeTable domain b (v 18) work lookup log ∧ StreamSpace domain v b work base input left n := by
  intro b
  have frame := ready.same 18 (by decide)
  have dest := ready.same 10 (by decide)
  have src := ready.source
  have := h.frameAway
  have := h.tableAway
  have := h.inputAway
  have := h.outputAway
  have := h.separate
  have := cur.valid
  have := cur.fits
  have away (i : Nat) (outside : i < u 9 ∨ u 9+92 ≤ i) : b i = m i :=
    takeRAM.outside _ _ _ _ _ i (by omega) (by omega)
  rw [frame]
  refine ⟨table.same (fun i lo hi => away i (by omega)) (fun i lo hi => away i (by omega)),
    ⟨?_,by omega,fun i lo hi => cur.mapped i (by omega) (by omega),?_,?_,h.endPtr,h.bytes,
     ?_,h.bound,cur.small,by omega,by omega,by omega,by omega,by omega⟩⟩
  · rw [frame,dest]
    exact h.span
  · rw [src]
    exact (read_same _ _ fun i lo hi => takeRAM.outside _ _ _ _ _ i (by omega) (by omega)).trans h.source
  · rw [src]
    exact (cur.take ok).residual
  intro i hi
  rw [away _ (by omega),h.data i hi]

theorem PartKept.advance (kept : PartKept u v) (after : AdvanceKept v w) : PartKept u w := by
  intro i hi
  refine (after i ?_).trans (kept i hi)
  simp at hi
  simp [hi]

theorem Dispatched.kept (h : Dispatched u v idx n left) : PartKept u v := by
  intro i hi
  simp at hi
  exact h.same i (by simp [hi])

theorem PartKept.group (kept : PartKept u v) (after : EmitKept v w) : PartKept u w := by
  intro i hi
  refine (after i ?_).trans (kept i hi)
  simp at hi
  simp [hi]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
