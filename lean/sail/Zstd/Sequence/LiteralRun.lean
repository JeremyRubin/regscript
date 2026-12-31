import Zstd.Sequence.LiteralSpan
import Zstd.Sequence.CopyDispatch

/-! Rejoin raw and repeated literal paths at the common deduction.
    The empty case skips the source and retains the old count. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {w r : Registers} {s : Cpu} {a : RAM}
  {base pos n src tag fuel : Nat}

private theorem LiteralSpan.raw (h : LiteralSpan domain w a base pos n src 0) (live : n ≠ 0)
    (stk : r 2 = w 2) (ptr : r 19 = src) :
    RawCopy domain r (copyDispatchRAM a (w 2) n (base+pos)) (base+pos) src n := by
  have range := h.bound
  have input := h.bytes
  rw [if_pos rfl] at range input
  refine ⟨by rw [stk]; exact h.stackEnd,by rw [stk]; exact h.frame,ptr,?_,?_,by omega,
    by rw [stk]; exact h.data,by rw [stk]; exact h.target,range,h.room,input,h.dest,h.apart rfl⟩
  · rw [stk]; exact copyDispatchRAM.destination a (w 2) n h.fits
  rw [stk]; exact copyDispatchRAM.count _ _ _ h.small

private theorem LiteralSpan.copied (h : LiteralSpan domain w a base pos n src tag) (live : n ≠ 0)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1214) w a) :
    let m := literalData w a (base+pos) src n tag
    Link.ThroughMemory text domain (fun back => ∃ k t, LiteralKept w t ∧
      readLE m 8 (w 2+24) = base+pos ∧ Link.AtPC text domain back k (ZstdPC.block+1365) t m) s := by
  intro m
  by_cases raw : tag = 0
  · subst tag
    obtain ⟨b,_,_,ptr,hold,path⟩ := zstdDispatchRaw hit h.toCopyDispatchInput live h.kind h.source
    have stk := hold 2 (by decide)
    have localCopy := h.raw live stk ptr
    apply (zstdCopyRaw path localCopy).map
    rintro back ⟨k,t,same,done⟩
    have ram : copyRawRAM b (copyDispatchRAM a (w 2) n (base+pos)) (base+pos) src n = m := by
      unfold copyRawRAM
      rw [stk]
      rfl
    have dst := localCopy.targetAfter
    rw [ram,stk] at dst
    rw [ram] at done
    refine ⟨k,t,?_,dst,done⟩
    intro i free ne quiet
    rw [same i free quiet]
    simp [volatile] at quiet
    exact hold i (by simp; omega)
  have kind := h.kind
  have := h.plain
  have := h.data
  have := h.target
  rw [show tag = 1 by omega] at kind
  have input := h.bytes
  rw [if_neg raw] at input
  obtain ⟨b,call,dst,byte,len,hold,path⟩ := zstdDispatchRLE hit h.toCopyDispatchInput live kind
    h.source input (by omega) h.room h.dest
  apply Link.ThroughMemory.fill path call
  intro back t ready ram same
  rw [dst,byte,len] at ram
  have mem : Covers back m domain := by
    unfold m literalData
    rw [if_neg raw]
    exact ram
  have target : readLE m 8 (w 2+24) = base+pos := by
    unfold m literalData
    rw [if_neg raw]
    refine (read_same _ _ ?_).trans (copyDispatchRAM.destination a (w 2) n h.fits)
    intro i lo hi
    rw [Link.fillBytes,if_neg (by omega)]
  refine .done ⟨1,t,?_,target,?_⟩
  · intro i free _ quiet
    rw [same i free quiet]
    simp [volatile] at quiet
    exact hold i (by simp; omega)
  exact verifier_image.segment (by decide : 0 < 1) ready mem (dest := address (ZstdPC.block+1365))
    (v := t) (after := m) (by
      have code : CopyDispatchCode (loadLinked text 0) ZstdPC.block := zstd_sequence_copy_dispatch
      rw [code.resume]
      exact Link.Reaches.tail _ _ _ _)

theorem LiteralSpan.run (h : LiteralSpan domain w a base pos n src tag)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1214) w a) :
    Link.ThroughMemory text domain (fun back => ∃ k t, LiteralKept w t ∧ t 12 = base+pos ∧
      Link.AtPC text domain back k (ZstdPC.block+1368) t (literalRAM w a (base+pos) src n tag)) s := by
  by_cases empty : n = 0
  · subst n
    obtain ⟨r,_,dst,keep,done⟩ := zstdDispatchZero hit h.toCopyDispatchInput
    refine .done ⟨_,r,?_,dst,done⟩
    intro i _ _ quiet
    simp [volatile] at quiet
    exact keep i (by simp; omega)
  apply (h.copied empty hit).map
  rintro back ⟨k,t,keep,dst,done⟩
  have stk := keep 2 (by decide) (by decide) rfl
  have count := (keep 22 (by decide) (by decide) rfl).trans h.count
  have left := keep 24 (by decide) (by decide) rfl
  obtain ⟨r,hold,ptr,run⟩ := zstdCopyDone done
    (by rw [stk]; exact h.stackEnd) (by rw [stk]; exact h.frame)
    (dst := base+pos) (by rw [stk]; exact dst) (by rw [count,left]; exact h.enough)
    (by rw [left]; exact h.lowCount)
  rw [stk,count,left] at run
  refine ⟨k+3,r,fun i free ne quiet => (hold i quiet).trans (keep i free ne quiet),ptr,?_⟩
  rw [literalRAM,if_neg empty]
  exact run

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
