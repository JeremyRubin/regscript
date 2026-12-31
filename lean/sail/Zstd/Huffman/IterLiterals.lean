import Zstd.Huffman.IterDispatch
import Zstd.Huffman.QueueZero

/-! Join the zero-byte path and the inline Huffman reader. Both leave
    the literal length in the high half of the spill at sp+32. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier Emit Zstd.LiteralSource

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {s : Cpu} {w t : Registers} {m a : RAM}
  {fuel base pos n work lo hi idx width : Nat}
  {tree : Zstd.Huffman} {ss : List Segment}

def LiteralChanges (stack dst n : Nat) (m a : RAM) :=
  ∀ i, (i < stack+24 ∨ stack+40 ≤ i) → (i < stack+108 ∨ stack+188 ≤ i) →
    (i < dst ∨ dst+n ≤ i) → a i = m i

theorem iterLiterals (run : IterRuns) (hit : Link.AtPC text domain s fuel (ZstdPC.block+1214) w m)
    (h : CopyDispatchInput domain w m base pos n)
    (q : Queue domain m (w 2+96) (w 18) work lo hi tree idx width ss)
    (out : Targets domain (w 2+96) (w 18) work lo hi (base+pos) n)
    (fits : n ≤ remaining ss) (page : w 20 = 4096) (size : w 25 = 64) :
    ∃ k t a, IterHeld w t ∧ LiteralChanges (w 2) (base+pos) n m a ∧
      readLE a 8 (w 2+32) = n * 2^32 ∧
      match copy .empty n ss with
      | none => Link.AtPC text domain s k (ZstdPC.block+502) t a
      | some (bytes,rest) => t 12 = base+pos ∧ Appended .empty bytes a (base+pos) n ∧
          (∃ j, Queue domain a (w 2+96) (w 18) work lo hi tree j width rest) ∧
          Link.AtPC text domain s k (ZstdPC.block+1368) t a := by
  by_cases zero : n = 0
  · subst n
    obtain ⟨t,_,dst,keep,go⟩ := zstdDispatchZero hit h
    obtain ⟨rest,empty,after⟩ := q.zero .empty
    rw [empty]
    refine ⟨_,t,_,?_,?_,copyCountRAM.count m (w 2) h.small,dst,?_,⟨idx,?_⟩,go⟩
    · exact fun i free => keep i (by simp at free; simp; omega)
    · exact fun i sp _ _ => store_outside _ _ _ _ _ (by omega)
    · exact ⟨rfl,by simp,fun i hi => by omega⟩
    exact queueAfterSpill after fun i far => store_outside _ _ _ _ _ (by omega)
  obtain ⟨r,same,go⟩ := zstdDispatchCoded hit h zero q.kind
  have stk := same 2 (by decide)
  have frame := same 18 (by decide)
  have len := (same 22 (by decide)).trans h.count
  have post := run (work := work) (lo := lo) (hi := hi) (idx := idx)
    (width := width) (dst := base+pos) (tree := tree) (ss := ss) .empty go
    (by rw [stk,frame]; exact queueAfterSpill q fun i far =>
      copyDispatchRAM.outside _ _ _ _ _ (.inr far))
    (by rw [stk,frame,len]; exact out)
    (by rw [stk]; exact fun i l b => h.stack i (by omega) (by omega))
    (by rw [stk]; exact copyDispatchRAM.destination _ _ _ h.fits)
    (by omega) (by omega) ((same 20 (by decide)).trans page) ((same 25 (by decide)).trans size)
  unfold IterRun at post
  rw [stk,frame,len] at post
  obtain ⟨k,t,a,keep,changes,result⟩ := post
  refine ⟨k,t,a,?_,?_,?_,?_⟩
  · exact fun i free => (keep i free).trans (same i (by simp at free; simp; omega))
  · exact fun i spill desc dst =>
      (changes i desc dst).trans (copyDispatchRAM.outside _ _ _ _ _ spill)
  · have := out.stack
    exact (read_same _ _ fun i l b => changes i (by omega) (by omega)).trans
      (copyDispatchRAM.count m (w 2) _ h.small)
  cases c : copy .empty n ss <;> rw [c] at result <;> exact result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
