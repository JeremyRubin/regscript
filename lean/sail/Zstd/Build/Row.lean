import Zstd.Build.RowBits
import Zstd.Build.RowEnter

/-! One complete row of build_fse. State one takes the short path.
    Both paths store the scaled base and bit count in place without
    overwriting the symbol, and advance by exactly one row. -/
namespace RegScript.RV64.SailProof.ZstdOp.Build

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {domain : Nat → Prop} {s : Cpu} {w t : Registers} {m : RAM}
  {freq : List Int} {log i x state fuel : Nat}

private theorem Frame.rowLog (h : Frame domain w log freq) (r : RowState w t log i)
    (pos : 0 < state) (bound : state < 2 * 2^log) (counter : t 7 = state)
    (hit : Link.AtPC text domain s fuel (if 2 ≤ state then ZstdPC.buildFse+68 else ZstdPC.buildFse+105) t m) :
    ∃ n u, n ≤ 23 ∧ RowState w u log i ∧ u 7 = state ∧ u 28 = state.log2 ∧
      Link.AtPC text domain s (fuel+n) (ZstdPC.buildFse+91) u m := by
  have limit := h.limit
  split at hit
  · have spread := hit.then_tail verifier_image (by decide) (zstd_build_row.spread rv t)
    have count := spread.then_tail verifier_image (by decide) (zstd_build_row.count rv _)
    refine ⟨23,rowPop rv (rowSpread rv t),by decide,r.transfer r.cursor ?_,counter,?_,count⟩
    · intro j free
      simp at free
      simp only [rowPop,rowSpread,put,free,↓reduceIte]
    rw [r.log2 (by omega) (by omega),counter]
  have small := hit.then_tail verifier_image (by decide) (zstd_build_row.small rv t)
  refine ⟨2,put t 28 (rv.plus 0 0),by decide,r.transfer r.cursor ?_,counter,?_,small⟩
  · intro j free
    simp at free
    rw [put,if_neg (by omega)]
  rw [show state = 1 by omega]
  rfl

private theorem Frame.writeRow (h : Frame domain w log freq) (r : RowState w t log i)
    (inside : i < 2^log) (pos : 0 < state) (bound : state < 2 * 2^log)
    (counter : t 7 = state) (power : t 28 = state.log2)
    (hit : Link.AtPC text domain s fuel (ZstdPC.buildFse+91) t
      (storeLE m 2 (counters w + 2 * x) (state+1))) :
    ∃ u, RowState w u log (i+1) ∧
      Link.AtPC text domain s (fuel+7) (if i+1 = 2^log then ZstdPC.buildFse+107 else ZstdPC.buildFse+98) u
        (rowMemory w m log i x state) := by
  obtain ⟨base,bits⟩ := h.rowFields r pos bound counter power
  have dest := h.dest
  have addr := r.cursor
  have first : rv.plus (t 10) (2^64-3) = w 10 + 4 * i := by
    change add _ _ = _
    unfold add
    omega
  have last : rv.plus (t 10) 0 = w 10 + 4 * i + 3 := by
    change add _ _ = _
    unfold add
    omega
  have next : rowFinish rv t 10 = w 10 + 4 * (i+1) + 3 := by
    change add (t 10) 4 = _
    unfold add
    omega
  refine ⟨rowFinish rv t,r.transfer next ?_,?_⟩
  · intro j free
    simp at free
    simp only [rowFinish,put,free,↓reduceIte]
  apply hit.then_segment verifier_image (by decide)
  change Link.Reaches domain (runSegment code rv 7 (ZstdPC.buildFse+91) t) _ _
  rw [zstd_build_row.write,first,last]
  refine Link.Reaches.store base (Link.Reaches.store bits ?_)
  have done : rowFinish rv t 10 = t 5 ↔ i+1 = 2^log := by rw [next,r.last]; omega
  simp only [done]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Frame.row (h : Frame domain w log freq) (r : RowState w t log i)
    (inside : i < 2^log) (symb : x < freq.length) (pos : 0 < state) (bound : state < 2 * 2^log)
    (symbol : readLE m 1 (sym w i) = x) (read : readLE m 2 (counters w + 2 * x) = state)
    (hit : Link.AtPC text domain s fuel (ZstdPC.buildFse+98) t m) :
    ∃ n u, n ≤ 37 ∧ RowState w u log (i+1) ∧
      Link.AtPC text domain s (fuel+n) (if i+1 = 2^log then ZstdPC.buildFse+107 else ZstdPC.buildFse+98) u
        (rowMemory w m log i x state) := by
  obtain ⟨_,a,n,loaded⟩ := h.fetchRow r inside symb bound symbol read hit
  obtain ⟨k,_,steps,b,val,power,counted⟩ := h.rowLog a pos bound n loaded
  obtain ⟨u,next,stored⟩ := h.writeRow b inside pos bound val power counted
  exact ⟨7+k+7,u,by omega,next,by rw [← Nat.add_assoc,← Nat.add_assoc]; exact stored⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Build
