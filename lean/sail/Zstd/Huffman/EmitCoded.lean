import Zstd.Huffman.EmitCodedState
import Zstd.Huffman.QueueRunState
import Zstd.Huffman.QueueZero

/-! From the call boundary back to the caller. The zero-length
    machine path leaves the descriptor unchanged, even when the
    model drops a trailing empty segment. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

open Zstd.LiteralSource

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a : RAM}
  {idx width work lo hi base pos fuel pc : Nat}
  {tree : Zstd.Huffman} {ss rest : List Segment} {old out : ByteArray}

theorem coded (run : Runs) (old : ByteArray)
    (hit : Link.AtPC Verifier.text domain s fuel ZstdPC.emit w m)
    (h : CodedSite domain w m work lo hi base pos)
    (q : Queue domain m (w 12) (w 10) work lo hi tree idx width ss)
    (link : w 1 = address pc) (fits : w 13 ≤ remaining ss) :
    CodedResult domain s w m pc work lo hi base pos tree width old (copy old (w 13) ss) := by
  by_cases zero : w 13 = 0
  · obtain ⟨rest,decoded,queue⟩ := q.zero old
    obtain ⟨v,keep,flag,back⟩ := empty hit h.toCallStack link zero
    rw [zero,decoded]
    refine ⟨_,v,_,keep,h.emptyStable zero,back,?_⟩
    exact ⟨flag,⟨by simp [zero],by simp,by simp [zero]⟩,idx,h.emptyQueue queue⟩
  have live := Nat.pos_of_ne_zero zero
  have res := h.resident q live
  obtain ⟨u,ready,path⟩ := codedEntry hit res
  have init : Queue domain (advancedAt w m pos) (u 9) (u 18) work lo hi tree idx width ss := by
    rw [ready.lit,ready.frame]
    exact h.advanced q live
  have targets : Targets domain (u 9) (u 18) work lo hi (u 10) (u 8) := by
    rw [ready.lit,ready.frame,ready.dst,ready.count]
    exact h.targets
  obtain ⟨k,t,a,same,untouched,done,result⟩ :=
    run old path init targets ready.avail (by rw [ready.count]; exact live)
      (by rw [ready.count]; exact fits) ready.limit ready.bits ready.offset ready.step
  rw [ready.lit,ready.dst,ready.count] at untouched
  obtain ⟨stable,spills⟩ := h.stable res untouched
  obtain ⟨v,keep,flag,back⟩ :=
    codedReturn done h.toCallStack link (ready.toProtected.part same) spills
  refine ⟨_,v,a,keep,stable,back,?_⟩
  rw [ready.count,ready.dst,ready.lit,ready.frame,← flag] at result
  exact result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
