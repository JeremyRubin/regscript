import Zstd.Huffman.EmitChunk

/-! The active bit stream is disjoint from both the output and
    the four-byte residual count. A later group has the same source. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v w : Registers} {m a : RAM} {s : Cpu}
  {input old output : ByteArray} {lookup : Nat → Option Zstd.Code}
  {work frame dst log n left used fuel : Nat}

structure StreamSpace (domain : Nat → Prop) (u : Registers) (m : RAM)
    (work base : Nat) (input : ByteArray) (left n : Nat) : Prop where
  span : OutputSpan domain (u 18) work (u 10) n
  fits : u 16+28 ≤ 2^64
  header : Mapped domain 12 (u 16+16)
  source : readLE m 8 (u 16+16) = base
  value : readLE m 4 (u 16+24) = left
  endPtr : base + input.size < 2^64
  bytes : Mapped domain input.size base
  data : ∀ i < input.size, (m (base + i)).toNat = Zstd.byteAt input i
  bound : left ≤ 8 * input.size
  small : left < 2^30
  frameAway : u 16+28 ≤ u 18 ∨ u 18+12 ≤ u 16+24
  tableAway : u 16+28 ≤ work+5120 ∨ work+9216 ≤ u 16+24
  inputAway : u 16+28 ≤ base ∨ base + input.size ≤ u 16+24
  outputAway : u 16+28 ≤ u 10 ∨ u 10+n ≤ u 16+16
  separate : base + input.size ≤ u 10 ∨ u 10+n ≤ base

theorem StreamSpace.next {base k next : Nat}
    (h : StreamSpace domain u m work base input left n)
    (table : CodeTable domain m (u 18) work lookup log)
    (kept : EmitKept u v) (dst : v 10 = u 10+k) (count : k ≤ n) (bits : next ≤ left)
    (read : readLE a 4 (u 16+24) = next)
    (outside : ∀ i, (i < u 10 ∨ u 10+k ≤ i) → (i < u 16+24 ∨ u 16+28 ≤ i) → a i = m i) :
    StreamSpace domain v a work base input next (n-k) ∧
      CodeTable domain a (v 18) work lookup log := by
  have ptr := kept 16 (by decide)
  have frame := kept 18 (by decide)
  have := h.inputAway
  have := h.outputAway
  have := h.separate
  have := h.frameAway
  have := h.tableAway
  have := h.span.away
  have := h.span.separate
  have := h.bound
  have := h.small
  rw [frame]
  refine ⟨⟨?_,by rw [ptr]; exact h.fits,by rw [ptr]; exact h.header,?_,
    by rw [ptr]; exact read,h.endPtr,h.bytes,?_,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega⟩,?_⟩
  · rw [frame,dst]
    exact h.span.slice k (n-k) (by omega)
  · rw [ptr]
    exact (read_same _ _ fun i lo hi => outside i (by omega) (by omega)).trans h.source
  · intro i hi
    rw [outside _ (by omega) (by omega),h.data _ hi]
  exact table.same (fun i lo hi => outside i (by omega) (by omega))
    (fun i lo hi => outside i (by omega) (by omega))

theorem Appended.join {middle : ByteArray} {k : Nat}
    (first : Appended old middle m dst n) (second : Appended middle output a (dst+n) k)
    (kept : ∀ i < n, a (dst + i) = m (dst + i)) :
    Appended old output a dst (n+k) := by
  have len := first.size
  have size := second.size
  refine ⟨by omega,?_,?_⟩
  · have sub := congrArg (fun bs : ByteArray => bs.extract 0 old.size) second.prior
    rw [ByteArray.extract_extract,Nat.zero_add,Nat.zero_add,
      Nat.min_eq_left (by omega),first.prior] at sub
    exact sub
  intro i hi
  by_cases earlier : i < n
  · have same := congrArg (fun bs : ByteArray => bs[old.size + i]?) second.prior
    change (output.extract 0 middle.size)[old.size + i]? = _ at same
    rw [getElem?_pos _ _ (by rw [ByteArray.size_extract]; omega),ByteArray.getElem_extract] at same
    simp only [Nat.zero_add] at same
    rw [getElem?_pos _ _ (by omega),same,kept i earlier,first.bytes i earlier]
  have found := second.bytes (i-n) (by omega)
  rw [show middle.size+(i-n) = old.size + i by omega,
    show dst+n+(i-n) = dst + i by omega] at found
  exact found

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
