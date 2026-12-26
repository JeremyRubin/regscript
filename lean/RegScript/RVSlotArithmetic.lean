import RegScript.ZstdBits

/-! Slot arithmetic shared by the linked page selectors. -/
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

end RegScript.RVSlot
