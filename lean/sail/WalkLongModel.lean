import WalkSliceModel

/-! The long forms reject operands with an equivalent short encoding.
  The program arm splits its big-endian field at bit ten. -/
namespace RegScript.RV64.SailProof.WalkBatch

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace LongSlice

open Slice

def upper (op : Alu) (f x : Nat) := op.join (op.left f 16) (op.left x 8)
def lower (op : Alu) (b : Nat) := op.right (op.left b 62) 54

def programValid (f x b d : UInt8) :=
  let field := ((f.toNat*256 + x.toNat)*256 + b.toNat)*256 + d.toNat
  255 < field / 1024 ∨ 255 < field % 1024

instance (f x b d : UInt8) : Decidable (programValid f x b d) := by
  unfold programValid; infer_instance

def scalarValid (f b d : UInt8) :=
  15 ≤ f.toNat % 64 ∨
    (d.toNat ≠ usual f b ∧ d.toNat ≠ 2 ∧ d.toNat ≠ 4 ∧ d.toNat ≠ 8)

instance (f b d : UInt8) : Decidable (scalarValid f b d) := by
  unfold scalarValid; infer_instance

theorem program_frame (f x b d k : UInt8) (bs : List UInt8) (indexed : Bool) :
    ReleaseSliceFields.frame (.program indexed) [k] (f::x::b::d::bs) =
      if programValid f x b d then some (.op [k,f,x,b,d] bs) else none := by
  rw [ReleaseSliceFields.scan_eq]
  by_cases ok : programValid f x b d
  · unfold programValid at ok ⊢
    simp [ReleaseSliceFields.size, ReleaseSliceFields.decode, ok, guard]
  unfold programValid at ok ⊢
  simp [ReleaseSliceFields.size, ReleaseSliceFields.decode, ok, guard, failure]

theorem scalar_frame (f x b d : UInt8) (bs : List UInt8) :
    ReleaseSliceFields.frame .scalar [0] (f::x::b::d::bs) =
      if scalarValid f b d then some (.op [0,f,x,b,d] bs) else none := by
  rw [ReleaseSliceFields.scan_eq]
  by_cases ok : scalarValid f b d
  · unfold scalarValid usual at ok ⊢
    simp [ReleaseSliceFields.size, ReleaseSliceFields.decode, ok, guard]
  unfold scalarValid usual at ok ⊢
  simp [ReleaseSliceFields.size, ReleaseSliceFields.decode, ok, guard, failure]

private theorem upper_small (f x : UInt8) :
    upper rv f.toNat x.toNat < 1024 ↔ f.toNat = 0 ∧ x.toNat < 4 := by
  have := f.toNat_lt
  have := x.toNat_lt
  change ((f.toNat <<< 16) % 2^64 ||| (x.toNat <<< 8) % 2^64) < 1024 ↔ _
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  constructor
  · intro h
    have left := Nat.lt_of_le_of_lt Nat.left_le_or h
    have right := Nat.lt_of_le_of_lt Nat.right_le_or h
    omega
  rintro ⟨zero, small⟩
  rw [zero, Nat.zero_mul, Nat.zero_mod, Nat.zero_or]
  omega

private theorem lower_zero (b : UInt8) :
    lower rv b.toNat = 0 ↔ b.toNat % 4 = 0 := by
  change ((b.toNat <<< 62) % 2^64) >>> 54 = 0 ↔ _
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

def programStatus (op : Alu) (f x b : Nat) :=
  op.mask (op.join (op.xor (op.ltU (upper op f x) 1024) 1) (op.ltU 0 (lower op b))) 1

theorem program_status (f x b d : UInt8) :
    programStatus rv f.toNat x.toNat b.toNat = if programValid f x b d then 1 else 0 := by
  have := b.toNat_lt
  have := d.toNat_lt
  have iff : programValid f x b d ↔
      ¬ (f.toNat = 0 ∧ x.toNat < 4) ∨ b.toNat % 4 ≠ 0 := by
    unfold programValid; omega
  have low : 0 < lower rv b.toNat ↔ b.toNat % 4 ≠ 0 :=
    Nat.pos_iff_ne_zero.trans (not_congr (lower_zero b))
  change ((sltu (upper rv f.toNat x.toNat) 1024 ^^^ 1 ||| sltu 0 (lower rv b.toNat)) &&& 1) = _
  unfold sltu
  simp only [upper_small, low, iff]
  split <;> split <;> simp_all

theorem scalar_selector (f : UInt8) :
    rv.mask (rv.signed 8 f.toNat) 63 = f.toNat % 64 :=
  (show ∀ i : Fin 256, rv.mask (rv.signed 8 i.val) 63 = i.val % 64 by decide +kernel) f.toFin

theorem scalar_mask (d : Nat) (small : d ≤ 8) :
    rv.mask (rv.right (rv.plus 0 235) (d % 64)) 1 =
      if d ≠ 2 ∧ d ≠ 4 ∧ d ≠ 8 then 1 else 0 :=
  (show ∀ i : Fin 9, rv.mask (rv.right (rv.plus 0 235) (i.val % 64)) 1 =
    if i.val ≠ 2 ∧ i.val ≠ 4 ∧ i.val ≠ 8 then 1 else 0 by decide +kernel) ⟨d,by omega⟩

end LongSlice

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
