import VerifierFetch
import Zstd.Huffman.WeightInitRefillShort
import Zstd.Huffman.WeightInitRefillVerifier

/-! The weight transition loop reads one backward field from this
    window, and performs a fresh refill for each row. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem zstdWeightRefill {domain : Nat → Prop} {s : Cpu} {u : Registers}
    {m : RAM} {fuel n : Nat} (hit : Link.AtPC text domain s fuel (ZstdPC.block+713) u m)
    (limit : u 12 = 63) (step : u 17 = 8) (count : (u 5+7)/8 = n)
    (small : u 5 < 2^30) (fits : u 10+n < 2^64) (bytes : Mapped domain n (u 10)) :
    ∃ k v, v 28 = readLE m (min n 8) (u 10+(n-8)) * 256^(8-n) ∧
      (∀ i, i ∉ [1,24,25,27,28,29,30,31] → v i = u i) ∧
      Link.AtPC text domain s k (ZstdPC.block+692) v m := by
  obtain ⟨_,left,size,_⟩ := lookCount.values (u := put u 15 (u 5)) small
  change weightRefillCount rv u 28 = u 5+7 at left
  change weightRefillCount rv u 29 = (u 5+7)/8 at size
  have branch := zstd_weight_refill.count rv u
  dsimp only at branch
  rw [limit,left] at branch
  suffices ∃ k v, v 28 = readLE m (min n 8) (u 10+(n-8)) * 256^(8-n) ∧
      WeightRefillKept (weightRefillCount rv u) v ∧ Link.AtPC text domain s k (ZstdPC.block+692) v m by
    obtain ⟨k,v,value,same,done⟩ := this
    refine ⟨k,v,value,?_,done⟩
    intro i free
    rw [same i free]
    simp at free
    simp only [weightRefillCount,put,free,↓reduceIte]
  by_cases short : n < 8
  · rw [if_neg (by omega)] at branch
    have ready := hit.then_tail verifier_image (by decide) branch
    rw [Nat.min_eq_left (by omega : n ≤ 8),Nat.sub_eq_zero_of_le (by omega : n ≤ 8),Nat.add_zero]
    exact zstd_weight_refill.shortRun verifier_image ready rfl (size.trans count)
      (by rw [left,count]) step short fits bytes
  rw [if_pos (by omega)] at branch
  have ready := hit.then_tail verifier_image (by decide) branch
  rw [Nat.min_eq_right (by omega : 8 ≤ n),Nat.sub_eq_zero_of_le (by omega : 8 ≤ n),
    Nat.pow_zero,Nat.mul_one,show u 10+(n-8) = u 10+n-8 by omega]
  exact ⟨_,zstd_weight_refill.wideRun verifier_image ready rfl (size.trans count)
    (by omega) fits bytes⟩


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
