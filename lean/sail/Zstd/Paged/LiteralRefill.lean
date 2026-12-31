import VerifierFetch
import Zstd.Paged.LiteralRefillVerifier
import Zstd.Paged.LiteralShort
import Zstd.Sequence.StatesBits

/-! Both refill paths produce the same padded reverse word. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v : Registers} {m : RAM} {s : Cpu}
  {input : ByteArray} {base n left fuel : Nat}

private theorem loadWindow (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+112) u m)
    (limit : u 23 = 63) (step : u 27 = 8) (count : (u 15+7)/8 = n)
    (small : u 15 < 2^30) (fits : base+n < 2^64)
    (safe : u 13+16 < 2^64) (slot : Mapped domain 8 (u 13+16))
    (ptr : readLE m 8 (u 13+16) = base) (bytes : Mapped domain n base) :
    ∃ k v, v 5 = readLE m (min n 8) (base+(n-8)) * 256^(8-n) ∧
      RefillKept u v ∧ Link.AtPC Verifier.text domain s k (ZstdPC.emit+150) v m := by
  obtain ⟨_,left,size,_⟩ := Block.lookCount.values (u := put u 15 (u 15)) small
  change refillCount rv u 16 = u 15+7 at left
  change refillCount rv u 17 = (u 15+7)/8 at size
  have code : RefillCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_paged_literal_refill
  have branch := code.count rv u
  dsimp only at branch
  rw [limit,left] at branch
  suffices ∃ k v, v 5 = readLE m (min n 8) (base+(n-8)) * 256^(8-n) ∧
      RefillKept (refillCount rv u) v ∧ Link.AtPC Verifier.text domain s k (ZstdPC.emit+150) v m by
    obtain ⟨k,v,value,same,done⟩ := this
    refine ⟨k,v,value,?_,done⟩
    intro i free
    rw [same i free]
    simp at free
    simp only [refillCount,put,free,↓reduceIte]
  by_cases short : n < 8
  · rw [if_pos (by omega)] at branch
    have ready := hit.then_tail verifier_image (by decide) branch
    rw [Nat.min_eq_left (by omega : n ≤ 8),Nat.sub_eq_zero_of_le (by omega : n ≤ 8),Nat.add_zero]
    exact code.shortRun verifier_image ready (size.trans count) (by rw [left,count])
      step short fits safe slot ptr bytes
  rw [if_neg (by omega)] at branch
  have ready := hit.then_tail verifier_image (by decide) branch
  rw [Nat.min_eq_right (by omega : 8 ≤ n),Nat.sub_eq_zero_of_le (by omega : 8 ≤ n),
    Nat.pow_zero,Nat.mul_one,show base+(n-8) = base+n-8 by omega]
  exact ⟨_,code.wideRun verifier_image ready (size.trans count)
    (by omega) fits safe slot ptr bytes⟩

theorem refill (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+112) u m)
    (limit : u 23 = 63) (step : u 27 = 8) (count : u 15 = left)
    (small : left < 2^30) (bound : left ≤ 8 * input.size) (fits : base + input.size < 2^64)
    (safe : u 13+16 < 2^64) (slot : Mapped domain 8 (u 13+16))
    (ptr : readLE m 8 (u 13+16) = base) (bytes : Mapped domain input.size base)
    (data : ∀ i < input.size, (m (base + i)).toNat = Zstd.byteAt input i) :
    ∃ k v, rv.left (v 5) (rv.mask (rv.subWord 0 (v 15)) 7 % 64) = Block.window input left 0 ∧
      RefillKept u v ∧ Link.AtPC Verifier.text domain s k (ZstdPC.emit+150) v m := by
  obtain ⟨k,v,word,keep,path⟩ := loadWindow (n := (left+7)/8) (base := base) hit limit step
    (by rw [count]) (by omega) (by omega) safe slot ptr (fun i lo hi => bytes i lo (by omega))
  refine ⟨k,v,?_,keep,path⟩
  rw [word,keep 15 (by decide),count]
  exact Block.window.loaded data rfl (by omega) (by omega) rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
