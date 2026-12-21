import RegScript.Nano.Curve.Multiply

namespace RegScript.NanoBase.Arithmetic

/-- For a near-power-of-two modulus, folding the high wires with
2^width ≡ complement avoids a division for each curve operation. -/
private def foldMod (width modulus : Nat) (scale : Nat → Nat) : Nat → Nat → Nat
  | 0, a => (divMod a modulus).2
  | fuel+1, a =>
    let high := a >>> width
    if high = 0 then
      if lt a modulus then a else sub a modulus
    else foldMod width modulus scale fuel (add (a % (2^width)) (scale high))

private theorem foldMod_eq (w d c : Nat) (partition : d+c = 2^w) (half : c ≤ d)
    (scale : Nat → Nat) (scale_eq : ∀ n, scale n = c*n) (fuel a : Nat) :
    foldMod w d scale fuel a = a % d := by
  induction fuel generalizing a with
  | zero => simp [foldMod, divMod_eq]
  | succ fuel ih =>
    simp only [foldMod, Nat.shiftRight_eq_div_pow, lt_eq, add_eq, sub_eq, decide_eq_true_eq, scale_eq]
    split
    · rename_i high
      have small := (Nat.div_eq_zero_iff).mp high
      have nonzero := Nat.two_pow_pos w
      split
      · exact (Nat.mod_eq_of_lt (by assumption)).symm
      · rw [Nat.mod_eq_sub_mod (by omega : d ≤ a), Nat.mod_eq_of_lt (by omega : a-d < d)]
    · rw [ih]
      have decomp : a % 2^w + c * (a / 2^w) + d * (a / 2^w) = a := by
        rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_comm c d, partition, Nat.mod_add_div]
      conv => rhs; rw [← decomp, Nat.add_mul_mod_self_left]

private def secpFold (hi : Nat) := add (hi <<< 32) (mul hi 977)

/-- A power of two is a mask. Other moduli close to a power of two
can use the same folding proof as the named curves. Use the packed
multiply when the complement has at most half the modulus width. -/
private def generalResidue (a d : Nat) :=
  let top := d.log2
  if d = 2^top then a &&& (2^top-1) else
    let w := top+1
    let c := 2^w-d
    if c ≤ d ∧ 2*c.log2 ≤ w then
      foldMod w d (fun high => Multiply.mul high c) (a.log2+1) a
    else (divMod a d).2

private theorem generalResidue_eq (a d : Nat) : generalResidue a d = a%d := by
  unfold generalResidue
  dsimp only
  split
  · rename_i power
    rw [Nat.and_two_pow_sub_one_eq_mod, ← power]
  · split
    · rename_i h
      have bound : d < 2^(d.log2+1) := Nat.lt_log2_self
      apply foldMod_eq _ _ (2^(d.log2+1)-d) (by omega) h.1
      intro n
      rw [Multiply.mul_eq, Nat.mul_comm]
    · simp [divMod_eq]

def residue (a d : Nat) :=
  if d = 2^256-2^32-977 then foldMod 256 d secpFold (a.log2+1) a
  else if d = 2^521-1 then foldMod 521 d id (a.log2+1) a
  else generalResidue a d

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 4096 in
theorem residue_eq (a d : Nat) : residue a d = a%d := by
  unfold residue
  split
  · subst d
    exact foldMod_eq _ _ (2^32+977) (by decide) (by decide) _ (by
      intro n; simp [secpFold, Nat.shiftLeft_eq, Nat.mul_comm]; omega) _ _
  · split
    · subst d
      exact foldMod_eq _ _ 1 (by decide) (by decide) _ (by simp) _ _
    · exact generalResidue_eq a d

def residueInt (a d : Int) : Int :=
  match a with
  | .ofNat n => .ofNat (residue n d.natAbs)
  | .negSucc n => addInt (.ofNat d.natAbs) (-Int.ofNat (residue n d.natAbs + 1))

theorem residueInt_eq (a d : Int) : residueInt a d = a%d := by
  cases a <;> cases d <;> simp only [residueInt, residue_eq, addInt_eq]
  all_goals rfl

end RegScript.NanoBase.Arithmetic
