import Zstd.Huffman.Queue

/-! A zero-byte request may discard an already empty fourth stream
    in the model. Its prepared bit count is necessarily zero. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

open Zstd.LiteralSource

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a : RAM}
  {ptr idx width frame work lo hi dst n base left next fuel : Nat}
  {tree : Zstd.Huffman} {ss rest : List Segment} {seg : Segment}
  {input old output : ByteArray}

private theorem Slots.empty (slots : Slots domain m ptr lo hi idx tree ss)
    (small : tree.log ≤ 11) (zero : remaining ss = 0) (old : ByteArray) :
    copy old 0 ss = some (old,[]) := by
  induction ss generalizing idx with
  | nil => rfl
  | cons seg ss ih =>
    obtain ⟨_,input,left,_,eq,empty⟩ := slots.head
    rw [remaining_cons] at zero
    have bits := empty (by omega)
    have h := ih slots.tail (by omega)
    rw [eq,show seg.available = 0 by omega]
    simp [copy,stream,Zstd.LiteralSource.read,guard,small,Zstd.grouped_eq _ _ _ _ _ _ small,
      Zstd.scalar,bits,finished,h]

theorem Queue.zero (q : Queue domain m ptr frame work lo hi tree idx width ss)
    (old : ByteArray) :
    ∃ rest, copy old 0 ss = some (old,rest) ∧ Queue domain m ptr frame work lo hi tree idx width rest := by
  by_cases zero : remaining ss = 0
  · have empty : quota ss = 0 := by have := quota_le ss; omega
    refine ⟨[],q.slots.empty q.codes.short zero old,⟨q.desc,q.codes,q.stack,q.buffer,
      q.workspace,q.top,q.kind,q.count.trans zero,q.index,q.size,q.avail.trans empty,
      by decide,q.small,q.positive,?_,?_,?_⟩⟩
    · simp [remaining]
    · exact True.intro
    · simp [Slots]
  have live := q.live (Nat.pos_of_ne_zero zero)
  refine ⟨ss,?_,q⟩
  cases ss with
  | nil => rfl
  | cons seg ss =>
    obtain ⟨_,input,left,_,eq,_⟩ := q.slots.head
    change 0 < seg.available at live
    rw [eq]
    simp [copy,stream,Zstd.LiteralSource.read,guard,q.codes.short,Zstd.grouped_eq _ _ _ _ _ _ q.codes.short,
      Zstd.scalar,live]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
