import Zstd.Huffman.WeightInitShort

/-! The byte count rounds the remaining bits up to a full byte.
    Both refill paths put the same left-justified window in a7. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {u : Registers}
  {m : RAM} {start fuel n base : Nat}

theorem WeightInitCode.look (code : WeightInitCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+519) u m)
    (data : u 10 = base) (count : (u 13+7)/8 = n) (small : u 13 < 2^30)
    (fits : base+n < 2^64) (bytes : Mapped domain n base) :
    ∃ k v, v 17 = readLE m (min n 8) (base+(n-8)) * 256^(8-n) ∧
      WeightLookKept u v ∧ Link.AtPC text domain s k (start+652) v m := by
  obtain ⟨_,left,size,_⟩ := lookCount.values (u := put u 15 (u 13)) small
  change weightLookCount rv u 15 = u 13+7 at left
  change weightLookCount rv u 11 = (u 13+7)/8 at size
  have branch := code.count rv u
  dsimp only at branch
  rw [show weightLookCount rv u 17 = 63 from rfl,left] at branch
  suffices ∃ k v, v 17 = readLE m (min n 8) (base+(n-8)) * 256^(8-n) ∧
      WeightLookKept (weightLookCount rv u) v ∧ Link.AtPC text domain s k (start+652) v m by
    obtain ⟨k,v,value,same,done⟩ := this
    refine ⟨k,v,value,?_,done⟩
    intro i free
    rw [same i free]
    simp at free
    simp only [weightLookCount,put,free,↓reduceIte]
  by_cases short : n < 8
  · rw [if_pos (by omega)] at branch
    have ready := hit.then_tail image (by decide) branch
    rw [Nat.min_eq_left (by omega : n ≤ 8),Nat.sub_eq_zero_of_le (by omega : n ≤ 8),Nat.add_zero]
    exact code.shortRun image ready data (size.trans count) (by rw [left,count]) short fits bytes
  rw [if_neg (by omega)] at branch
  have ready := hit.then_tail image (by decide) branch
  rw [Nat.min_eq_right (by omega : 8 ≤ n),Nat.sub_eq_zero_of_le (by omega : 8 ≤ n),
    Nat.pow_zero,Nat.mul_one,show base+(n-8) = base+n-8 by omega]
  exact ⟨_,code.wideRun image ready data (size.trans count) (by omega) fits bytes⟩


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
