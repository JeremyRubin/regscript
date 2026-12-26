import Zstd.Paged.CodedHeader

/-! The payload and the following sequence section are disjoint
    subspans of the original block, even after building a new tree. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Coded

open Verifier Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u t r v j : Registers} {m a z : RAM}
  {fuel work pc : Nat} {tree : Zstd.Huffman}


def bytes (m : RAM) (p n : Nat) : ByteArray :=
  ⟨Array.ofFn fun i : Fin n => m (p + i.val)⟩

theorem bytes.size (m : RAM) (p n : Nat) : (bytes m p n).size = n := by
  simp [bytes,ByteArray.size]

theorem bytes.get (m : RAM) (p n i : Nat) (lt : i < n) :
    Zstd.byteAt (bytes m p n) i = (m (p + i)).toNat := by
  rw [Zstd.byteAt,getElem?_pos _ i (by rw [bytes.size]; exact lt)]
  simp [bytes,ByteArray.getElem_eq_getElem_data]

theorem Ready.read (ready : Ready domain u m work t r z tree)
    (ctx : Compressed domain u m work) (i : Nat)
    (lo : u 11 ≤ i) (hi : i < u 11+u 12) : z i = m i := by
  have := ctx.data
  have := ctx.frame
  have := ctx.input.top
  have := ctx.separate
  exact (ready.mem i (by omega) (by omega) (by omega) (by omega)).trans
    ((codedRAM.scratch u m).outside ctx.input.space i (.inr (by omega)))

theorem Ready.input (ready : Ready domain u m work t r z tree)
    (ctx : Compressed domain u m work) (h : Header u m t) :
    Streams.Input domain r z (bytes m (r 12) (r 23)) := by
  have := ready.beginAt
  have := ready.endsAt
  have := h.bounds
  have := ctx.size
  have := ctx.input.range
  have := ctx.input.top
  have := ctx.frame
  have := ctx.data
  have := ready.stack
  have len := bytes.size m (r 12) (r 23)
  refine ⟨by rw [ready.fields 8 (by decide)]; exact h.countBound ctx,
    by omega,len.symm,by omega,by omega,fun i l b => ctx.input.source i (by omega) (by omega),?_⟩
  intro i inside
  rw [bytes.get _ _ _ _ (by omega),ready.read ctx _ (by omega) (by omega)]

variable {b : RAM}

theorem Ready.sequenceEntry (ready : Ready domain u m work t r z tree)
    (ctx : Compressed domain u m work) (h : Header u m t)
    (same : Streams.Keep r j) (stable : Streams.Stable r z b) :
    Sequences.Entry domain u j b (bytes m (t 9) (t 18)) (t 9) (t 8) := by
  have := h.bounds
  have := ctx.input.range
  have := ctx.input.top
  have := ctx.frame
  have := ctx.data
  have := ready.stack
  have len := bytes.size m (t 9) (t 18)
  have kept (i) (used : i ∈ [8,9,10,13,14,18,19]) : j i = t i := by
    refine (same i ?_).trans (ready.fields i used)
    simp at used ⊢
    omega
  refine ⟨same.fixed ready.toFixed,(kept 10 (by decide)).trans h.state,
    (kept 13 (by decide)).trans h.out,(kept 14 (by decide)).trans h.limit,kept 8 (by decide),
    kept 9 (by decide),(kept 18 (by decide)).trans len.symm,by rw [h.count]; exact h.fits,
    ctx.limit,ctx.input.toStack,by omega,fun i l b => ctx.input.source i (by omega) (by omega),?_,
    fun i l b => ctx.header i l (by omega)⟩
  intro i inside
  rw [stable _ (.inr (by omega)),ready.read ctx _ (by omega) (by omega),bytes.get _ _ _ _ (by omega)]

structure Installed (domain : Nat → Prop) (u : Registers) (m : RAM) (work : Nat)
    (t r j : Registers) (z b : RAM) (tree : Zstd.Huffman) : Prop where
  sequence : Sequences.Entry domain u j b (bytes m (t 9) (t 18)) (t 9) (t 8)
  table : Emit.CodeTable domain b (u 10) work (Zstd.prepareTable tree.runs) tree.log
  stable : Streams.Stable r z b
  saved : ∀ i, sp u+744 ≤ i → i < u 2 → b i = Block.saved u m i
  outside : Outside u work m b
  tag : readLE b 4 (sp u+104) = kind (byte u m)
  count : readLE b 4 (sp u+108) = t 8
  ptr : readLE b 8 (sp u+192) = t 9
  len : readLE b 8 (sp u+200) = t 18

theorem Ready.saved (ready : Ready domain u m work t r z tree)
    (ctx : Compressed domain u m work) (stable : Streams.Stable r z b)
    (i : Nat) (lo : sp u+744 ≤ i) (hi : i < u 2) : b i = Block.saved u m i := by
  have := ctx.above
  have := ctx.frame
  rw [stable.above ready.toFixed i lo,ready.mem i (by omega) (by omega) (by omega) (by omega)]
  exact codedRAM.scratch u m i (.inr lo)

theorem Ready.outside (ready : Ready domain u m work t r z tree)
    (ctx : Compressed domain u m work) (stable : Streams.Stable r z b) :
    Outside u work m b := by
  have := ctx.input.top
  have := ready.stack
  intro i stack header table
  rw [stable i (by omega),ready.mem i (by omega) (by omega) header table]
  exact (codedRAM.scratch u m).outside ctx.input.space i (by omega)

theorem Ready.install (ready : Ready domain u m work t r z tree)
    (ctx : Compressed domain u m work) (h : Header u m t)
    (same : Streams.Keep r j) (stable : Streams.Stable r z b) :
    Installed domain u m work t r j z b tree := by
  have := ctx.input.top
  have := ready.stack
  have := ctx.above
  have := ctx.frame
  obtain ⟨tag,count,ptr,len⟩ := h.fields ctx
  refine ⟨ready.sequenceEntry ctx h same stable,ready.table.same ?_ ?_,stable,ready.saved ctx stable,
    ready.outside ctx stable,(read_same _ _ ?_).trans tag,(read_same _ _ ?_).trans count,
    (read_same _ _ ?_).trans ptr,(read_same _ _ ?_).trans len⟩
  · exact fun i l b => stable i (.inr (by omega))
  · exact fun i l b => stable i (.inr (by omega))
  all_goals
    exact fun i l b => (stable i (by omega)).trans
      (ready.mem i (by omega) (by omega) (by omega) (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Coded
