import Zstd.Huffman.QueueTraverse
import Zstd.Huffman.QueueRunState
import Zstd.Huffman.EmitAdvancePart

/-! The emitter branches to a common return site on success and
    failure, with the status in x20. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

open Zstd.LiteralSource

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a : RAM}
  {ptr idx width frame work lo hi dst n base left next fuel : Nat}
  {tree : Zstd.Huffman} {ss rest : List Segment} {seg : Segment}
  {input old output : ByteArray}

def emitter : Site where
  view := id
  kept := PartKept
  trans p q := fun i h => (q i h).trans (p i h)
  ready u _ := u 11 = 63 ∧ u 12 = 64 ∧ u 13 = 4096 ∧ u 14 = 8
  entry := ZstdPC.emit+249
  accept := ZstdPC.emit+360
  reject := ZstdPC.emit+360
  ok v := v 20 = 1
  failed v := v 20 = 0

private theorem visits : Visits emitter domain := by
  intro s u m idx total width available left fuel work log base lookup input old r
    hit table cur space ready avail _ live small
  obtain ⟨limit,bits,offset,step⟩ := ready
  have one := part old hit table cur space avail live small limit bits offset step
  change Visit emitter domain s u m old idx total width available left
    (partRead lookup log input left old (u 8) available)
  cases res : partRead lookup log input left old (u 8) available with
  | none =>
    rw [res] at one
    obtain ⟨k,v,a,keep,flag,out,done⟩ := one
    exact ⟨k,v,a,keep,out,flag,done⟩
  | some p =>
    obtain ⟨next,out⟩ := p
    rw [res] at one
    obtain ⟨k,v,a,d,done⟩ := one
    refine ⟨k,v,a,d.kept,⟨d.index,d.count,d.length,d.capacity,d.residual,d.bounded,d.outside⟩,
      d.appended,?_⟩
    simp only [show emitter.view = id from rfl,id_eq]
    split at done <;> rename_i last
    · rw [if_pos last]
      exact ⟨d.success,done⟩
    rw [if_neg last]
    exact ⟨⟨(d.kept 11 (by decide)).trans limit,(d.kept 12 (by decide)).trans bits,
      (d.kept 13 (by decide)).trans offset,(d.kept 14 (by decide)).trans step⟩,
      d.request,d.kept 9 (by decide),d.dst,d.kept 18 (by decide),d.avail,done⟩

theorem run : Runs := by
  intro domain s u m work lo hi idx width fuel tree ss old hit q out avail live fits
    limit bits offset step
  have walk := visits.traverse old hit q out ⟨limit,bits,offset,step⟩ avail live fits
  change Traverse emitter domain s u m work lo hi tree width old (copy old (u 8) ss) at walk
  cases res : copy old (u 8) ss with
  | none =>
    rw [res] at walk
    obtain ⟨k,v,a,keep,stable,flag,done⟩ := walk
    exact ⟨k,v,a,keep,stable,done,flag⟩
  | some p =>
    obtain ⟨buf,rest⟩ := p
    rw [res] at walk
    obtain ⟨k,v,a,keep,stable,flag,bytes,pending',done⟩ := walk
    exact ⟨k,v,a,keep,stable,done,flag,bytes,pending'⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
