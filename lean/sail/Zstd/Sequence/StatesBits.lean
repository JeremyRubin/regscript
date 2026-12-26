import Link.Image
import RegScript.ZstdWord

/-! Reduce a loaded window to the backward bit reader, independently
    of how many bytes the linked look loop read on this path. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 400000

variable {m : RAM} {input : ByteArray} {base n left marker used width : Nat}

private theorem littleRead (bytes : ∀ i, i < input.size →
    (m (base + i)).toNat = Zstd.byteAt input i)
    (off k : Nat) (inside : off+k ≤ input.size) :
    readLE m k (base+off) = Zstd.little input off k := by
  induction k generalizing off with
  | zero => rfl
  | succ k ih =>
    rw [readLE,Zstd.little,bytes off (by omega),Nat.add_assoc,ih _ (by omega)]

private theorem shiftCount (small : marker < 2^32) (pos : marker % 8 = left % 8) :
    rv.mask (rv.subWord 0 marker) 7 % 64 = 8*((left+7)/8)-left := by
  change ((subw 0 marker) &&& 7) % 64 = _
  rw [show (7 : Nat) = 2^3-1 by decide, Nat.and_two_pow_sub_one_eq_mod, subw, sx]
  split <;> omega

def window (input : ByteArray) (left used : Nat) :=
  (Zstd.look input left <<< used) % 2^64

theorem window.loaded (bytes : ∀ i, i < input.size →
    (m (base + i)).toNat = Zstd.byteAt input i)
    (count : (left+7)/8 = n) (bound : n ≤ input.size)
    (small : marker < 2^32) (pos : marker % 8 = left % 8) :
    rv.left (readLE m (min n 8) (base+(n-8)) * 256^(8-n))
      (rv.mask (rv.subWord 0 marker) 7 % 64) = window input left 0 := by
  rw [shiftCount small pos,littleRead bytes _ _ (by omega),window,Zstd.look_eq]
  dsimp only
  rw [count,Nat.shiftLeft_zero,Nat.mod_mod,show n-(n-8) = min n 8 by omega,
    show 8-min n 8 = 8-n by omega,Nat.shiftLeft_add,Nat.shiftLeft_eq _ (8*(8-n)),
    Nat.pow_mul]
  rfl

theorem window.advance (input : ByteArray) (left used : Nat) (small : width < 64) :
    rv.left (window input left used) (width % 64) = window input left (used+width) := by
  rw [Nat.mod_eq_of_lt small]
  change slli _ _ = _
  simp only [slli,window,Nat.shiftLeft_eq,Nat.mod_mul_mod,Nat.mul_assoc,Nat.pow_add]

theorem wordDifference {x y : Nat} (le : y ≤ x) (small : x < 2^31) :
    rv.subWord x y = x-y := by
  change subw _ _ = _
  unfold subw sx
  split <;> omega

theorem window.read (input : ByteArray) (fits : used+width ≤ 57) (ok : used+width ≤ left) :
    rv.right (rv.right (window input left used) 1) (rv.subWord 63 width % 64) =
      Zstd.bitRead input (left-(used+width)) width := by
  rw [wordDifference (by omega) (by decide),Nat.mod_eq_of_lt (by omega),← Nat.sub_sub]
  exact Zstd.lookField_eq input left used width fits ok

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
