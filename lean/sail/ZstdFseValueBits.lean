import ZstdFseValueCode
import RegScript.ZstdFse

/-! The RV64 word operations produce the low frequency bits and a
    threshold. The adjustment uses a signed intermediate even though
    the decoded frequency and both fields are unsigned. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

open ZstdFse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure ValueInput (w : Registers) : Prop where
  width : w 22 = (w 19+1).log2
  low : 1 ≤ w 22
  high : w 22 ≤ 9
  ready : w 22 ≤ w 30
  tight : w 30 < w 22 + 8
  fits : w 18 < 2 ^ w 30
  live : 0 < w 19
  small : w 19 ≤ 512
  two : w 16 = 2
  one : w 5 = 1
  ones : w 17 = 2^64-1
  ptr : w 24 < 2^64
  size : w 9 < 2^64

def valueLow (w : Registers) := w 18 % radix (w 19)
def valueRest (w : Registers) := w 18 / radix (w 19)
def pendingBits (w : Registers) := w 30 - w 22

variable {w : Registers}

theorem ValueInput.lowFits (_h : ValueInput w) : valueLow w < radix (w 19) := by
  have : 0 < radix (w 19) := Nat.two_pow_pos _
  exact Nat.mod_lt _ this

theorem ValueInput.restFits (h : ValueInput w) : valueRest w < 2 ^ pendingBits w := by
  have nz : 0 < radix (w 19) := Nat.two_pow_pos _
  rw [valueRest, Nat.div_lt_iff_lt_mul nz, pendingBits, radix, ← h.width,
    ← Nat.pow_add, Nat.sub_add_cancel h.ready]
  exact h.fits

private theorem subWordExact {x y : Nat} (lo : y ≤ x) (hi : x < 2^31) :
    rv.subWord x y = x-y := by
  change subw _ _ = _
  unfold subw sx
  split <;> omega

private theorem shiftExact {x n : Nat} (small : x < 2^31) (narrow : n < 32) :
    rv.shift x n = x / 2^n := by
  change srlw _ _ = _
  rw [srlw,Nat.mod_eq_of_lt (show x < 2^32 by omega),Nat.mod_eq_of_lt narrow,
      Nat.shiftRight_eq_div_pow,sx,if_pos (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) small)]

private theorem minusTwo {x : Nat} (lo : 2 ≤ x) (hi : x ≤ 1024) :
    rv.addWord x (2^64-2) = x-2 := by
  have form : (x + (2^64-2)) % 2^32 = x-2 := by omega
  simp only [rv,addw,form]
  rw [sx, if_pos (by omega)]

theorem extraShift {x : Nat} (b : x < 256) :
    rv.mask x 1 = x%2 ∧ rv.shift x 1 = x/2 :=
  ⟨Nat.and_two_pow_sub_one_eq_mod x 1, shiftExact (by omega) (by decide)⟩

theorem extraDrop {n : Nat} (lo : 1 ≤ n) (hi : n ≤ 8) :
    rv.addWord n (2^64-1) = n-1 := by
  have form : (n + (2^64-1)) % 2^32 = n-1 := by omega
  simp only [rv,addw,form]
  rw [sx, if_pos (by omega)]

/-- The mask is formed by sign-extending a shifted word of ones and
    then complementing all 64 bits. Only nine shift counts are live. -/
private theorem extractMask (h : ValueInput w) :
    rv.xor (rv.leftWord (w 17) (w 22)) (2^64-1) = radix (w 19)-1 := by
  have table : ∀ i : Fin 10,
      rv.xor (rv.leftWord (2^64-1) i.val) (2^64-1) = 2 ^ i.val-1 := by decide +kernel
  rw [h.ones, radix, ← h.width]
  exact table ⟨w 22, Nat.lt_succ_of_le h.high⟩

theorem ValueInput.radixBound (h : ValueInput w) : radix (w 19) ≤ 512 := by
  rw [radix, ← h.width]
  exact Nat.pow_le_pow_right (by decide) h.high

private theorem twice (h : ValueInput w) : rv.leftWord (w 16) (w 22) = 2*radix (w 19) := by
  rw [h.two,radix,← h.width]
  have table : ∀ i : Fin 10, rv.leftWord 2 i.val = 2*2 ^ i.val := by decide +kernel
  exact table ⟨w 22,Nat.lt_succ_of_le h.high⟩

private theorem bias (h : ValueInput w) :
    rv.subWord (rv.leftWord (w 16) (w 22)) (w 19) = threshold (w 19)+2 := by
  obtain ⟨lo,_⟩ := readCount_bound h.live h.lowFits false
  have := h.radixBound
  rw [twice h, subWordExact (by omega) (by omega), threshold]
  omega

structure Extracted (w t : Registers) : Prop where
  threshold : t 21 = ZstdFse.threshold (w 19)
  diff : t 25 = ZstdFse.threshold (w 19)+2
  low : t 23 = valueLow w
  data : t 18 = valueRest w
  count : t 30 = pendingBits w
  kept : ∀ i, i ≠ 11 → i ≠ 18 → i ≠ 21 → i ≠ 23 → i ≠ 25 → i ≠ 30 → t i = w i

private theorem extractFields (op : Alu) (w : Registers) :
    let t := extractRegs op w
    let diff := op.subWord (op.leftWord (w 16) (w 22)) (w 19)
    let mask := op.xor (op.leftWord (w 17) (w 22)) (2^64-1)
    t 21 = op.addWord diff (2^64-2) ∧ t 25 = diff ∧ t 23 = op.mask (w 18) mask ∧
    t 18 = op.shift (w 18) (w 22) ∧ t 30 = op.subWord (w 30) (w 22) ∧
    ∀ i, i ≠ 11 → i ≠ 18 → i ≠ 21 → i ≠ 23 → i ≠ 25 → i ≠ 30 → t i = w i := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i a b c d e f
  simp only [extractRegs,put,a,b,c,d,e,f,↓reduceIte]

theorem extractRegs.result (h : ValueInput w) : Extracted w (extractRegs rv w) := by
  have high := h.high
  have tight := h.tight
  have bound : w 18 < 2^31 := Nat.lt_of_lt_of_le h.fits (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨cut,diff,low,data,count,kept⟩ := extractFields rv w
  refine ⟨?_,diff.trans (bias h),?_,?_,count.trans (subWordExact h.ready (by omega)),kept⟩
  · have := h.radixBound
    rw [cut,bias h,minusTwo (x := threshold (w 19)+2) (by omega) (by unfold threshold; omega)]
    omega
  · rw [low,extractMask h]
    exact Nat.and_two_pow_sub_one_eq_mod (w 18) (w 19+1).log2
  · rw [data,shiftExact (n := w 22) bound (by omega), valueRest, radix, h.width]

/-- A negative intermediate is possible when the radix is one more
    than the threshold. The final ADDIW cancels the bias of two. -/
theorem adjustExact (h : ValueInput w) :
    rv.addWord (rv.plus
        (rv.subWord (rv.leftWord (w 5) (w 22)) (threshold (w 19)+2)) (valueLow w)) 2 =
      valueLow w + (radix (w 19) - threshold (w 19)) := by
  have table : ∀ i : Fin 10, rv.leftWord 1 i.val = 2 ^ i.val := by decide +kernel
  have shift : rv.leftWord (w 5) (w 22) = radix (w 19) := by
    rw [h.one,radix,← h.width]
    exact table ⟨w 22,Nat.lt_succ_of_le h.high⟩
  rw [shift]
  have fits := h.lowFits
  have limit := h.radixBound
  have cut := (readCount_bound h.live fits true).2.1
  change addw (add (subw (radix (w 19)) (threshold (w 19)+2)) (valueLow w)) 2 = _
  unfold addw add subw sx
  split <;> split <;> omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
