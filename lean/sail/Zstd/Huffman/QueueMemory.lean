import Zstd.Huffman.Queue

/-! A linked read changes the output, the current residual bit count
    and the descriptor counters. All later bit streams remain intact. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

open Zstd.LiteralSource

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a : RAM}
  {ptr idx width frame work lo hi dst n base left next fuel : Nat}
  {tree : Zstd.Huffman} {ss rest : List Segment} {seg : Segment}
  {input old output : ByteArray}

structure Targets (domain : Nat → Prop) (ptr frame work lo hi dst n : Nat) : Prop
    extends OutputSpan domain frame work dst n where
  stack : ptr+92 ≤ dst
  input : hi ≤ dst ∨ dst+n ≤ lo

theorem Targets.slice (h : Targets domain ptr frame work lo hi dst n)
    (i k : Nat) (inside : i+k ≤ n) :
    Targets domain ptr frame work lo hi (dst + i) k := by
  have := h.stack
  have := h.input
  exact ⟨h.toOutputSpan.slice i k inside,by omega,by omega⟩

theorem Queue.cursor
    (q : Queue domain m ptr frame work lo hi tree idx width (seg :: ss))
    (slot : Slot domain m ptr lo hi idx base input left) :
    Cursor domain m ptr idx (remaining (seg :: ss)) width seg.available left :=
  ⟨q.desc,q.index,q.count,q.size,q.avail,slot.value,slot.valid,q.bound,q.small,
    quota_le (seg :: ss),slot.small⟩

theorem Queue.space
    (q : Queue domain m (u 9) (u 18) work lo hi tree idx width (seg :: ss))
    (slot : Slot domain m (u 9) lo hi idx base input left)
    (out : Targets domain (u 9) (u 18) work lo hi (u 10) n) :
    PartSpace domain u m work base input idx left n := by
  have := slot.stop
  have := slot.start
  have := q.buffer
  have := q.top
  have := q.workspace
  have := out.input
  exact ⟨out.toOutputSpan,slot.addr,by omega,slot.bytes,slot.data,slot.bound,.inl q.stack,
    .inl (by omega),.inl (by omega),.inl out.stack,by omega⟩

def Untouched (ptr dst n : Nat) (m a : RAM) :=
  ∀ i, (i < ptr+12 ∨ ptr+92 ≤ i) → (i < dst ∨ dst+n ≤ i) → a i = m i

theorem PartOutside.keep (out : PartOutside u m a idx n) (valid : idx < 4) :
    Untouched (u 9) (u 10) n m a :=
  fun i lo hi => out i hi (by omega) (by omega) (by omega) (by omega)

theorem Queue.afterCodes
    (q : Queue domain m ptr frame work lo hi tree idx width ss)
    (out : Targets domain ptr frame work lo hi dst n) (same : Untouched ptr dst n m a) :
    CodeTable domain a frame work (Zstd.prepareTable tree.runs) tree.log := by
  have := out.away
  have := out.separate
  have := q.stack
  have := q.workspace
  exact q.codes.same (fun i l h => same i (by omega) (by omega))
    (fun i l h => same i (by omega) (by omega))

theorem Slot.after (slot : Slot domain m (u 9) lo hi idx base input left)
    (out : Targets domain (u 9) frame work lo hi (u 10) n)
    (buffer : u 9+92 ≤ lo) (same : PartOutside u m a idx n)
    (read : readLE a 4 (u 9+16 * idx+24) = next) (bound : next ≤ left) :
    Slot domain a (u 9) lo hi idx base input next := by
  have := slot.start
  have := slot.stop
  have := slot.valid
  have := slot.bound
  have := slot.small
  have := out.input
  have := out.stack
  refine ⟨slot.valid,?_,read,slot.start,slot.stop,slot.bytes,?_,by omega,by omega⟩
  · exact (read_same _ _ fun i l h => same i (by omega) (by omega) (by omega)
      (by omega) (by omega)).trans slot.addr
  exact fun i h => by rw [same.keep slot.valid _ (by omega) (by omega),slot.data _ h]

theorem Slots.after (slots : Slots domain m (u 9) lo hi (idx+1) tree ss)
    (out : Targets domain (u 9) frame work lo hi (u 10) n)
    (buffer : u 9+92 ≤ lo) (same : PartOutside u m a idx n) :
    Slots domain a (u 9) lo hi (idx+1) tree ss := by
  intro i seg get
  obtain ⟨p,b,k,slot,eq,empty⟩ := slots i seg get
  have := slot.valid
  have := slot.start
  have := slot.stop
  have := out.input
  have := out.stack
  have keep (j : Nat) (l : u 9+16 * (idx+1)+16 ≤ j) (h : j < u 9+80) : a j = m j :=
    same j (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨p,b,k,{ slot with addr := ?_, value := ?_, data := ?_ },eq,empty⟩
  · exact (read_same _ _ fun j l h => keep j (by omega) (by omega)).trans slot.addr
  · exact (read_same _ _ fun j l h => keep j (by omega) (by omega)).trans slot.value
  exact fun j h => by rw [same.keep (by omega) _ (by omega) (by omega),slot.data _ h]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
