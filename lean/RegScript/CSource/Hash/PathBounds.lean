import RegScript.CSource.Hash.Path

namespace RegScript.CSource.HashPath

def width (packed : UInt8) := 1 + (packed.toNat >>> rules.input.shift)
def nodeBytes (packed : UInt8) := 1 + (packed.toNat &&& rules.input.mask)
def depth (mode : UInt8) := mode.toNat &&& rules.input.levels
def hasLeaf (mode : UInt8) := mode.toNat >>> rules.input.leafShift

theorem width_eq (p : UInt8) : width p = 1 + p.toNat / 32 := by
  simp [width, inputs, Nat.shiftRight_eq_div_pow]

theorem size_eq (p : UInt8) : nodeBytes p = 1 + p.toNat % 32 := by
  rw [nodeBytes, inputs]
  change 1 + (p.toNat &&& (2^5-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem depth_eq (m : UInt8) : depth m = m.toNat % 128 := by
  rw [depth, inputs]
  change (m.toNat &&& (2^7-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem leaf_eq (m : UInt8) : hasLeaf m = m.toNat / 128 := by
  simp [hasLeaf, inputs, Nat.shiftRight_eq_div_pow]

def shiftBits (packed : UInt8) :=
  rules.input.index.1 * (rules.input.index.2 - width packed)

def fits (packed : UInt8) (index : Nat) :=
  index ≤ (2^64-1 : Nat) >>> shiftBits packed

instance (p : UInt8) (i : Nat) : Decidable (fits p i) := by unfold fits; infer_instance

theorem width_bounds (p : UInt8) : 1 ≤ width p ∧ width p ≤ 8 ∧ shiftBits p < 64 := by
  have := p.toNat_lt
  simp only [shiftBits, inputs, width_eq]
  omega

theorem fits_iff (p : UInt8) (i : Nat) : fits p i ↔ i < 256^(1 + p.toNat/32) := by
  have t : ∀ w : Fin 9, 1 ≤ w.val → ((2^64-1 : Nat) >>> (8 * (8-w.val))) + 1 = 256^w.val := by
    decide +kernel
  have b := width_bounds p
  have h := t ⟨width p,by omega⟩ b.1
  change ((2^64-1 : Nat) >>> (8 * (8-width p))) + 1 = 256^width p at h
  rw [fits, shiftBits, inputs, ← width_eq, ← h]
  exact Nat.lt_succ_iff.symm

def parentBytes (pre w n : Nat) :=
  pre + rules.input.factors.1 * w + rules.input.factors.2 * n

theorem parent_eq (pre w n : Nat) : parentBytes pre w n = pre + 2*w + 2*n := by
  rw [parentBytes, inputs]

/-- Each level reads exactly one sibling out of the single bulk read.
The count and the offset arithmetic fit unsigned int before widening. -/
theorem level_bounds (m p : UInt8) (h : Nat) (lo : rules.loop.start ≤ h) (hi : h ≤ depth m) :
    let n := nodeBytes p
    let w := width p
    let k := (h - rules.loop.offset) * n
    k + n = h * n ∧ k + n ≤ depth m * n ∧ depth m * n < 2^32 ∧
    rules.loop.fromEnd ≤ w ∧ w - rules.loop.fromEnd < 8 ∧ n ≤ 32 ∧ h < 256 := by
  rw [rounds] at lo ⊢
  have b := width_bounds p
  have deep : depth m < 128 := by rw [depth_eq]; omega
  have size : nodeBytes p ≤ 32 := by rw [size_eq]; omega
  dsimp only at lo ⊢
  have next : (h - 1) * nodeBytes p + nodeBytes p = h * nodeBytes p := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel lo]
  have small := Nat.mul_le_mul (Nat.le_of_lt deep) size
  exact ⟨next, by rw [next]; exact Nat.mul_le_mul_right _ hi, by omega, by omega, by omega, size, by omega⟩

end RegScript.CSource.HashPath
