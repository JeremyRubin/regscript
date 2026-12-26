import Zstd.Huffman.IterRuns
import Zstd.Sequence.CopyDispatch

/-! The linked literal dispatcher saves the destination and the literal
    count before entering the inline Huffman reader. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier Emit Zstd.LiteralSource

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {w t : Registers} {m a : RAM}
  {fuel base pos n work lo hi idx width : Nat}
  {tree : Zstd.Huffman} {ss : List Segment}

theorem zstdDispatchCoded (hit : Link.AtPC text domain s fuel (6833+1214) w m)
    (h : CopyDispatchInput domain w m base pos n) (live : n ≠ 0)
    (kind : readLE m 4 (w 2+104) = 2) :
    ∃ r, (∀ i, i ∉ [10,11,12] → r i = w i) ∧
      Link.AtPC text domain s (fuel+13) (6833+1244) r
        (copyDispatchRAM m (w 2) n (base+pos)) := by
  have bound : CopyDispatchCode (loadLinked text 0) 6833 := zstd_sequence_copy_dispatch
  have beginRun := zstd_sequence_copy_dispatch.beginRun verifier_image hit h
  rw [if_neg live] at beginRun
  obtain ⟨_,dst,keep⟩ := h.values
  let t := copyEnter rv w base
  have := h.top
  have tagged : Link.AtPC text domain s (fuel+11) (6833+1225) (put t 10 2)
      (copyDispatchRAM m (w 2) n (base+pos)) := by
    apply beginRun.then_segment verifier_image (k := 3) (by decide)
    rw [bound.tag,keep 2 (by decide),
      show rv.plus (w 2) 24 = w 2+24 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (w 2) 104 = w 2+104 from Nat.mod_eq_of_lt (by omega)]
    have value := (copyDispatchRAM.tag m (w 2) n (base+pos)).trans kind
    unfold copyDispatchRAM at value ⊢
    exact Link.Reaches.store dst (Link.Reaches.load (fun i l b => h.stack i (by omega)
      (by omega)) value (Link.Reaches.tail _ _ _ _))
  refine ⟨put (put t 10 2) 11 1,?_,?_⟩
  · intro i free
    simp at free
    simp only [put,free,↓reduceIte]
    exact keep i (by simp; omega)
  exact tagged.then_tail verifier_image (by decide)
    ((zstd_sequence_copy_dispatch.rle rv _).trans (by rfl))

theorem queueAfterSpill
    (q : Queue domain m (w 2+96) (w 18) work lo hi tree idx width ss)
    (same : ∀ i, w 2+40 ≤ i → a i = m i) :
    Queue domain a (w 2+96) (w 18) work lo hi tree idx width ss := by
  have := q.stack
  have := q.buffer
  have := q.workspace
  exact q.same (fun i l b => same i (by omega)) (fun i l b => same i (by omega))
    (fun i l b => same i (by omega)) (fun i l b => same i (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
