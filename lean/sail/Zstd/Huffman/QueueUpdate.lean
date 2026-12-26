import Zstd.Huffman.QueueMemory

/-! The out-of-line and inlined readers update the same descriptor.
    Re-establish its relation to the pending list after one visit. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

open Zstd.LiteralSource

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a : RAM}
  {ptr idx width frame work lo hi dst n base left next fuel : Nat}
  {tree : Zstd.Huffman} {ss rest : List Segment} {seg : Segment}
  {input old output : ByteArray}

structure Update (u : Registers) (m a : RAM) (idx total width available left n next : Nat) :
    Prop where
  index : readLE a 4 (u 9+80) = if available-n = 0 then idx+1 else idx
  count : readLE a 4 (u 9+12) = total-n
  length : readLE a 4 (u 9+84) = width
  capacity : readLE a 4 (u 9+88) = nextAvailable (total-n) width (available-n)
  residual : readLE a 4 (u 9+16 * idx+24) = next
  bounded : next ≤ left
  outside : PartOutside u m a idx n

def pendingStreams (tree : Zstd.Huffman) (input : ByteArray) (next available : Nat)
    (ss : List Segment) :=
  if available = 0 then ss else stream tree input next available :: ss

theorem Fresh.tail (h : Fresh width (ss.map Segment.available)) :
    Fresh width (ss.tail.map Segment.available) := by
  cases ss with
  | nil => exact True.intro
  | cons x xs =>
    rw [List.map_cons,Fresh] at h
    exact h.2

theorem Queue.update
    (q : Queue domain m (u 9) frame work lo hi tree idx width (seg :: ss))
    (slot : Slot domain m (u 9) lo hi idx base input left)
    (out : Targets domain (u 9) frame work lo hi (u 10) n)
    (d : Update u m a idx (remaining (seg :: ss)) width seg.available left n next)
    (inside : n ≤ seg.available) :
    let more := pendingStreams tree input next (seg.available-n) ss
    quota more = nextAvailable (remaining (seg :: ss)-n) width (seg.available-n) ∧
    n + remaining more = remaining (seg :: ss) ∧
    Queue domain a (u 9) frame work lo hi tree (if seg.available-n = 0 then idx+1 else idx)
      width more := by
  intro more
  have same := d.outside.keep slot.valid
  have rows := q.afterCodes out same
  have tag : readLE a 4 (u 9+8) = 2 ∨ readLE a 4 (u 9+8) = 3 := by
    have := out.stack
    rw [read_same (mem := a) (other := m) 4 (u 9+8) fun i l h => same i (by omega) (by omega)]
    exact q.kind
  have later := q.slots.tail.after out q.buffer d.outside
  have fresh : Fresh width (ss.map Segment.available) := q.fresh
  have size := q.bound
  have h := remaining_cons seg ss
  have quotaEq : quota more = nextAvailable (remaining (seg :: ss)-n) width
      (seg.available-n) := by
    unfold more pendingStreams nextAvailable
    split
    · rw [show remaining (seg :: ss)-n = remaining ss by omega,fresh.first]
    rfl
  have rem : n+remaining more = remaining (seg :: ss) := by
    unfold more pendingStreams
    split
    · omega
    rw [remaining_cons]
    simp only [stream]
    omega
  refine ⟨quotaEq,rem,q.desc,rows,q.stack,q.buffer,q.workspace,q.top,tag,d.count.trans
    (by omega),d.index,d.length,d.capacity.trans quotaEq.symm,by omega,
    q.small,q.positive,?_,?_,?_⟩
  · rw [quotaEq,nextAvailable]
    have := q.positive
    split <;> omega
  · unfold more pendingStreams
    split
    · exact fresh.tail
    exact fresh
  unfold more pendingStreams
  split
  · exact later
  refine Slots.cons (slot.after out q.buffer d.outside d.residual d.bounded) rfl ?_ later
  simp only [stream]
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
