import RegScript.ZstdNativeOutput

/-! The RV64 lowering combines the multiplication and the constant
displacement. Keep the load choice observable as well as the return
value so a redundant read past the tape cannot pass this comparison. -/
namespace RegScript.RVSlot
open Zstd

def scale (i : Nat) := (i <<< 3) - (i <<< 1)
def offset (i : Nat) := (scale i - 384) >>> 3
def shift (i : Nat) := scale i &&& 6
def width (i : Nat) := if i < 64 then 0 else if shift i < 3 then 1 else 2

def optimized (tape : ByteArray) (i : Nat) : Nat :=
  if i < 64 then i else
    let lo := byteAt tape (offset i)
    let word := if shift i < 3 then lo else lo ||| (byteAt tape (offset i + 1) <<< 8)
    (word >>> shift i) &&& 63

theorem scale_eq (i : Nat) : scale i = i * 6 := by
  simp only [scale, Nat.shiftLeft_eq]
  omega

theorem offset_eq (i : Nat) : offset i = (i - 64) * 6 / 8 := by
  rw [offset, scale_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- Six bits per slot makes bit zero clear. The subtracted displacement
is a multiple of eight, so it cannot affect the in-byte shift. -/
theorem shift_eq (i : Nat) : shift i = i * 6 % 8 := by
  have double : scale i = (i * 3) <<< 1 := by
    rw [scale_eq, Nat.shiftLeft_eq]
    omega
  rw [shift, double, show (6 : Nat) = 3 <<< 1 from rfl, ← Nat.shiftLeft_and_distrib,
    show (i * 3 &&& 3) = i * 3 % 4 from Nat.and_two_pow_sub_one_eq_mod _ 2, Nat.shiftLeft_eq]
  omega

private theorem bit_shift {i : Nat} (scheduled : 64 ≤ i) :
    (i - 64) * 6 &&& 7 = shift i := by
  rw [show (7 : Nat) = 2^3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, shift_eq]
  omega

theorem access_eq (i : Nat) :
    RestrictedC.pageSlot.access Native.slots i =
      if i < 64 then .done i else .read ((i - 64) * 6) (offset i)
        (if shift i < 3 then .byte else .le16) := by
  simp only [RestrictedC.pageSlot, RestrictedC.SlotProgram.access, RestrictedC.Test.eval,
    RestrictedC.Scalar.eval, Native.slots]
  simp only [RestrictedC.Comparison.test, decide_eq_true_eq]
  by_cases direct : i < 64
  · simp only [direct, if_true]
  · rw [bit_shift (by omega : 64 ≤ i), offset_eq]
    simp only [direct, if_false]
    by_cases small : shift i < 3
    · rw [if_neg (by omega : ¬ shift i > 2), if_pos small]
    · rw [if_pos (by omega : shift i > 2), if_neg small]

theorem optimized_eq (tape : ByteArray) (i : Nat) :
    optimized tape i = Native.slotAt tape i := by
  simp only [Native.slotAt, RestrictedC.SlotProgram.run, access_eq, optimized]
  split
  · rfl
  · rename_i late
    simp only [RestrictedC.pageSlot, RestrictedC.Scalar.eval]
    rw [bit_shift (by omega : 64 ≤ i)]
    split <;> rfl

theorem wire_eq (tape : ByteArray) (i : Nat) :
    optimized tape i = pageSlot wordRead tape i := by
  rw [optimized_eq, Native.slotAt_eq]

theorem read_bounds {body physical h i} (ok : admit body physical = some h)
    (present : i * Native.page < h.size) : offset i + width i ≤ h.tape.length := by
  have room := Native.slot_load_bounds ok present
  rw [access_eq] at room
  unfold width
  split
  · rw [offset_eq]
    omega
  · rename_i late
    rw [if_neg late] at room
    split <;> rename_i test <;> simp only [test, if_true, if_false] at room <;> exact room.2.2

end RegScript.RVSlot
