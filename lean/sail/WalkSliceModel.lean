import WalkOperandFields
import RegScript.ReleaseSliceFields

/-! The short SLICE encoding is minimal when the explicit width
  differs from the inferred one, or no width code is present. -/
namespace RegScript.RV64.SailProof.WalkBatch

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Slice

open ReleaseSliceFields

def tag (f : UInt8) := f.toNat / 16 % 4

def usual (f b : UInt8) := inferred f.toNat b.toNat

def width (k d : Nat) := if k = 0 then d else 2^k

def valid (k d : Nat) := k = 0 ∨ width k d ≠ d

instance (k d : Nat) : Decidable (valid k d) := by unfold valid; infer_instance

theorem frame_cons (f x b : UInt8) (bs : List UInt8) :
    frame .short [] (f::x::b::bs) =
      if valid (tag f) (usual f b) then some (.op [f,x,b] bs) else none := by
  rw [scan_eq]
  by_cases implicit_ : f.toNat / 16 % 4 = 0
  · simp [size, ReleaseSliceFields.decode, guard, tag, usual, valid, width, implicit_]
  by_cases redundant : 2^(f.toNat / 16 % 4) = inferred f.toNat b.toNat <;>
    simp [size, ReleaseSliceFields.decode, guard, tag, usual, valid, width, implicit_, redundant,
      failure]

theorem usual_small (f b : UInt8) : usual f b < 256 := by
  have := b.toNat_lt
  unfold usual inferred
  split <;> omega

theorem tag_small (f : UInt8) : tag f < 4 := Nat.mod_lt _ (by decide)

theorem tag_bits (f : UInt8) :
    rv.right (rv.left (rv.signed 8 f.toNat) 58) 62 = tag f ∧
    (rv.signedKey (rv.signed 8 f.toNat) < rv.signedKey 0 ↔ 128 ≤ f.toNat) :=
  (show ∀ i : Fin 256, rv.right (rv.left (rv.signed 8 i.val) 58) 62 = i.val / 16 % 4 ∧
    (rv.signedKey (rv.signed 8 i.val) < rv.signedKey 0 ↔ 128 ≤ i.val) by decide +kernel) f.toFin

theorem power_eq {k : Nat} (small : k < 4) :
    rv.leftWord (rv.plus 0 1) k = 2^k :=
  (show ∀ i : Fin 4, rv.leftWord (rv.plus 0 1) i.val = 2 ^ i.val by decide +kernel) ⟨k,small⟩

def checkWidth (k d n : Nat) :=
  let diff := rv.ltU 0 (rv.xor (rv.addWord n 0) (rv.addWord d 0))
  rv.mask (rv.join (rv.ltU k 1) diff) 1

theorem checkWidth_eq {k d : Nat} (small : k < 4) (bound : d < 256) :
    checkWidth k d (width k d) = if valid k d then 1 else 0 :=
  (show ∀ i : Fin 4, ∀ j : Fin 256,
      checkWidth i.val j.val (width i.val j.val) = if valid i.val j.val then 1 else 0 by
      decide +kernel) ⟨k, small⟩ ⟨d, bound⟩

theorem byte_width (f b : UInt8) (bytes : 128 ≤ f.toNat) :
    rv.plus b.toNat 0 = usual f b := by
  rw [usual, ReleaseSliceFields.inferred, if_pos bytes]
  exact Nat.mod_eq_of_lt (by have := b.toNat_lt; omega)

theorem bit_width (f b : UInt8) (bits : ¬ 128 ≤ f.toNat) (nonzero : b.toNat ≠ 0) :
    rv.right (rv.plus b.toNat 7) 3 = usual f b := by
  have := b.toNat_lt
  rw [usual, ReleaseSliceFields.inferred, if_neg bits,
    show rv.plus b.toNat 7 = b.toNat+7 from Nat.mod_eq_of_lt (by omega)]
  change (b.toNat+7) >>> 3 = max 1 ((b.toNat+7)/8)
  rw [Nat.shiftRight_eq_div_pow]
  omega

end Slice

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
