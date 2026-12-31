import Zstd.Huffman.QueueTraverse
import Zstd.Huffman.InlineEntry

/-! The inlined loop reloads its original destination from the stack.
    Failure branches to the block epilogue instead of returning a flag. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

open Zstd.LiteralSource

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a : RAM}
  {ptr idx width frame work lo hi dst n base left next fuel : Nat}
  {tree : Zstd.Huffman} {ss rest : List Segment} {seg : Segment}
  {input old output : ByteArray}

namespace Inline

def reader (domain : Nat → Prop) (dst : Nat) : Site where
  view := view
  kept := Block.IterHeld
  trans p q := fun i h => (q i h).trans (p i h)
  ready u m := Mapped domain 8 (u 2+24) ∧ readLE m 8 (u 2+24) = dst ∧
    u 25 = 64 ∧ u 20 = 4096 ∧ u 2+188 ≤ u 11
  entry := ZstdPC.block+1253
  accept := ZstdPC.block+1368
  reject := ZstdPC.block+502
  ok v := v 12 = dst
  failed _ := True

private theorem visits (part : Parts) : Visits (reader domain dst) domain := by
  intro s u m idx total width available left fuel work log base lookup input old r
    hit table cur space ready avail positive live small
  obtain ⟨slot,src,bits,offset,above⟩ := ready
  have one := part old hit table cur space above slot avail positive live small bits offset
  change Visit (reader domain dst) domain s u m old idx total width available left
    (partRead lookup log input left old (u 10) available)
  cases res : partRead lookup log input left old (u 10) available with
  | none =>
    rw [res] at one
    obtain ⟨k,v,a,keep,out,done⟩ := one
    exact ⟨k,v,a,keep,out,trivial,done⟩
  | some p =>
    obtain ⟨next,out⟩ := p
    rw [res] at one
    obtain ⟨k,v,a,d,done⟩ := one
    refine ⟨k,v,a,d.kept,⟨d.index,d.count,d.length,d.capacity,d.residual,d.bounded,d.outside⟩,
      d.appended,?_⟩
    simp only [show (reader domain dst).view u 8 = u 10 from rfl]
    split at done <;> rename_i last
    · rw [if_pos last]
      exact ⟨d.target.trans src,done⟩
    rw [if_neg last]
    have sp := d.kept 2 (by decide)
    have spilled : readLE a 8 (u 2+24) = dst := by
      refine (read_same _ _ ?_).trans src
      intro i lo hi
      apply d.outside.keep cur.valid
      · exact Or.inl (show i < u 2+96+12 by omega)
      exact Or.inl (show i < u 11 by omega)
    have atDst := d.dst
    refine ⟨⟨by rw [sp]; exact slot,by rw [sp]; exact spilled,
      (d.kept 25 (by decide)).trans bits,(d.kept 20 (by decide)).trans offset,by omega⟩,
      d.request,congrArg (·+96) sp,d.dst,d.kept 18 (by decide),d.avail,done⟩

theorem traverse (part : Parts) : Block.IterRuns := by
  intro domain s u m work lo hi dst idx width fuel tree ss old hit q out slot dest
    live fits offset bits
  obtain ⟨v,keep,n,ptr,avail,start⟩ := entry hit q.desc slot dest q.avail
    (Nat.lt_of_le_of_lt (quota_le ss) q.bound) (Nat.lt_of_le_of_lt fits q.bound)
  have sp := keep 2 (by decide)
  have frame := keep 18 (by decide)
  have walk := Visits.traverse (site := reader domain dst) (visits part)
    (work := work) (lo := lo) (hi := hi) (tree := tree) (idx := idx) (width := width)
    (ss := ss) old start
  have hq : Queue domain m (v 2+96) (v 18) work lo hi tree idx width ss := by
    rw [sp,frame]; exact q
  have target : Targets domain (v 2+96) (v 18) work lo hi (v 11) (v 10) := by
    rw [sp,frame,n,ptr]; exact out
  have go := walk hq target ⟨by rw [sp]; exact slot,by rw [sp]; exact dest,
    (keep 25 (by decide)).trans bits,(keep 20 (by decide)).trans offset,target.stack⟩
    avail (show 0 < v 10 by omega) (show v 10 ≤ remaining ss by omega)
  change Traverse (reader domain dst) domain s v m work lo hi tree width old
    (copy old (v 10) ss) at go
  rw [n] at go
  obtain ⟨k,w,a,same,stable,result⟩ := go
  change Untouched (v 2+96) (v 11) (v 10) m a at stable
  rw [sp,ptr,n] at stable
  refine ⟨k,w,a,(reader domain dst).trans keep same,stable,?_⟩
  cases answer : copy old (u 22) ss with
  | none =>
    rw [answer] at result
    exact result.2
  | some p =>
    obtain ⟨buf,rest⟩ := p
    rw [answer] at result
    obtain ⟨ret,bytes,after,path⟩ := result
    change Appended old buf a (v 11) (v 10) at bytes
    change ∃ j, Queue domain a (v 2+96) (v 18) work lo hi tree j width rest at after
    rw [ptr,n] at bytes
    rw [sp,frame] at after
    exact ⟨ret,bytes,after,path⟩

end Inline

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
