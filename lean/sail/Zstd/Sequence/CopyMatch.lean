import Zstd.Sequence.CopyMatchSelect
import Zstd.Sequence.CopyMatchPair
import Zstd.Sequence.CopyMatchSeed

/-! Both paths retire at the call to advance with the same overlap
semantics. Each memcpy call has separately checked disjoint spans. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier
open FourHNative (nativeSchedule)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem zstdCopyMatch {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM}
    {fuel p d n : Nat} (hit : Link.AtPC text domain s fuel (ZstdPC.block+1368) w m)
    (h : CopyMatch.Input domain w p d n)
    (count : readLE m 8 (w 2+32) = w 22 * 2^32) :
    Link.ThroughMemory text domain
      (CopyMatch.Done domain w (nativeSchedule.run (CopyMatch.spilled m (w 2) p d) p d n)) s := by
  have := h.room
  have src : readLE (CopyMatch.spilled m (w 2) p d) 8 (w 2+32) = p-d :=
    read_store _ _ _ _ (by omega)
  obtain ⟨t,active,dist,remain,start⟩ := h.start hit count
  split at start
  · exact h.seed active dist src start
  have test := CopyMatch.dispatch.overlap rv t
  rw [dist,active.len,h.len] at test
  split at test
  · exact h.seed active dist src (start.then_tail verifier_image (by decide) test)
  obtain ⟨lane,k,r,fits,cover,next,offset,path⟩ := h.select active
    (start.then_tail verifier_image (by decide) test) (remain (by omega)) (by omega) (by omega)
  exact h.paired next offset lane fits cover (by omega) src path

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
