import WalkExplicitFormat

/-! DIVUW divides the remaining bytes by a nonzero stride. The
  comparison uses a sign-extended capacity, but the quotient always
  fits in a positive signed word or is zero. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel pc addr workspace n i j used left : Nat}
  {hdr : Compute.Header} {xs ys tail : ReleaseDirectory.Wire} {program : List UInt8}
  {ids : List UInt8} {banks : List ReleaseDirectory.Bank} {bank : ReleaseDirectory.Bank}
  {base layout raw cap cursors count : Nat}

def strideOf (base : Nat) := if layoutWord base ≤ 520 then layoutWord base else layoutWord base-518

def widthOf (base : Nat) := if layoutWord base ≤ 520 then layoutWord base else layoutWord base-520

def variableMask (base : Nat) := if layoutWord base ≤ 520 then 0 else 2^64-1

theorem validWord.stride (ok : validWord base) : 0 < strideOf base ∧ strideOf base ≤ 522 := by
  unfold strideOf
  unfold validWord at ok
  split <;> omega

theorem validWord.width (ok : validWord base) : 0 < widthOf base ∧ widthOf base ≤ 520 := by
  unfold widthOf
  unfold validWord at ok
  split <;> omega

theorem variableWord (base : Nat) :
    rv.plus (rv.ltU (layoutWord base) 521) (2^64-1) = variableMask base := by
  simp only [rv, add, sltu, variableMask]
  split <;> split <;> omega

theorem strideWord (ok : validWord base) :
    rv.plus (layoutWord base) (rv.mask (variableMask base) (2^64-518)) = strideOf base := by
  unfold variableMask strideOf
  unfold validWord at ok
  split
  · rw [show rv.mask 0 (2^64-518) = 0 by decide]
    exact Nat.mod_eq_of_lt (by omega)
  rw [show rv.mask (2^64-1) (2^64-518) = 2^64-518 by decide]
  simp only [rv, add]; omega

theorem quotaWord (ok : validWord base) (room : used ≤ 520000) :
    rv.divideWord (rv.subWord 520000 used) (strideOf base) =
      (520000-used) / strideOf base := by
  obtain ⟨pos, bound⟩ := ok.stride
  have left : rv.subWord 520000 used = 520000-used := by
    simp only [rv, subw, sx]; split <;> omega
  rw [left]
  change divuw _ _ = _
  rw [divuw, Nat.mod_eq_of_lt (show strideOf base < 2^32 by omega), if_neg (by omega),
    Nat.mod_eq_of_lt (show 520000-used < 2^32 by omega)]
  have := Nat.div_le_self (520000-used) (strideOf base)
  exact signSmall (by omega)

theorem quotaTest (ok : validWord base) (room : used ≤ 520000) (cap : Nat) :
    (520000-used) / strideOf base < rv.signed 32 cap ↔ 520000 < used+cap*strideOf base := by
  have := Nat.div_le_self (520000-used) (strideOf base)
  have bound : cap ≤ (520000-used) / strideOf base ↔ used+cap*strideOf base ≤ 520000 := by
    rw [Nat.le_div_iff_mul_le ok.stride.1]
    omega
  change _ < sx 32 cap ↔ _
  unfold sx
  split <;> omega

theorem capBound (ok : validWord base) (fits : used+cap*strideOf base ≤ 520000) : cap ≤ 520000 := by
  have : cap ≤ cap*strideOf base := Nat.le_mul_of_pos_right cap ok.stride.1
  omega

structure PricedBank (w : Registers) (base used cap : Nat) : Prop extends Formatted w base where
  stride : w 13 = strideOf base
  capacity : w 14 = cap
  offset : w 15 = used
  mask : w 16 = variableMask base

theorem quotaValues (op : Alu) (w : Registers) (used cap : Nat) (arena : w 27 = 520000) :
    let t := quotaRegs op w used
    let u := put t 14 (op.signed 32 cap)
    Restores w u ∧ u 10 = w 10 ∧ u 11 = w 11 ∧ u 12 = w 12 ∧
      u 13 = op.plus (w 12) (op.mask (u 16) (2^64-518)) ∧ u 14 = op.signed 32 cap ∧
      u 15 = op.signed 32 used ∧ u 16 = op.plus (op.ltU (w 12) 521) (2^64-1) ∧
      t 14 = op.plus (w 2) (op.plus 16384 2008) ∧
      t 17 = op.divideWord (op.subWord 520000 (u 15)) (u 13) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · intro k _ quiet
    have free : k ≠ 13 ∧ k ≠ 14 ∧ k ≠ 15 ∧ k ≠ 16 ∧ k ≠ 17 := by
      simp [volatile] at quiet; omega
    simp only [quotaRegs, put, free, ↓reduceIte]
  exact congrArg (fun x => op.divideWord (op.subWord x (op.signed 32 used))
    (op.plus (w 12) (op.mask (op.plus (op.ltU (w 12) 521) (2^64-1)) (2^64-518)))) arena

theorem BankPlacement.checkQuota (code : BankPlacement (loadLinked text 0) site)
    (image : Link.Image text) (bounds : FieldBounds domain v origin len)
    (hit : Link.AtPC text domain s fuel (site-215) w m) (args : TableArgs domain v w)
    (regs : BankRegs v w i left) (format : Formatted w base) (ok : validWord base)
    (offset : readLE m 4 (v 2+9732) = used) (room : used ≤ 520000)
    (loaded : readLE m 4 (v 2+18392) = cap) :
    ∃ t, Link.AtPC text domain s (fuel+12)
        (if 520000 < used+cap*strideOf base then site+135 else site-203) t m ∧
      Restores w t ∧ (used+cap*strideOf base ≤ 520000 → PricedBank t base used cap) := by
  obtain ⟨same, raw, flag, value, step, capacity, size, mask, pointer, quotient⟩ :=
    quotaValues rv w used cap regs.arena
  have := bounds.room
  rw [format.value, variableWord] at mask
  rw [format.value, mask, strideWord ok] at step
  rw [signSmall (n := used) (by omega)] at size
  rw [size, step, quotaWord ok room] at quotient
  have target : rv.plus (quotaRegs rv w used 14) 0 = v 2+18392 := by
    rw [pointer, args.sp]; simp only [rv, add]; omega
  refine ⟨_, ?_, same, ?_⟩
  · apply hit.then_segment image (by decide)
    rw [code.quota, args.baseAddress,
      show rv.plus (v 2+9728) 4 = v 2+9732 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => bounds.stack k (by omega) (by omega)) offset ?_
    dsimp only
    rw [target]
    refine Link.Reaches.load (fun k lo hi => bounds.stack k (by omega) (by omega)) loaded ?_
    simp only [quotient, capacity, quotaTest ok room]
    split <;> exact Link.Reaches.tail _ _ _ _
  intro fits
  have := capBound ok fits
  exact ⟨⟨raw.trans format.raw, flag.trans format.array, value.trans format.value⟩, step,
    capacity.trans (signSmall (by omega)), size, mask⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
