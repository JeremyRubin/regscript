import RegScript.Nano.Arithmetic

namespace RegScript.NanoBase.Multiply

/-- Two wires per column hold a carry-save accumulator. Unlike an
ordinary addition this step passes no carry between adjacent columns. -/
private def parity (a b c : Nat) := (a ^^^ b) ^^^ c
private def majority (a b c : Nat) := (a &&& b) ||| ((a ^^^ b) &&& c)

private def bitLane (v : Nat) (i : Nat) : UInt32 := if v.testBit i then 1 else 0

/-- Each unbounded packed operation evaluates the same NAND networks
as the word evaluator independently on all its occupied bit lanes. -/
theorem gates (a b c i : Nat) :
    (parity a b c).testBit i = (xor32 (xor32 (bitLane a i) (bitLane b i)) (bitLane c i) != 0) ∧
    (majority a b c).testBit i = (majority32 (bitLane a i) (bitLane b i) (bitLane c i) != 0) := by
  simp only [parity, majority, bitLane, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
    xor32_eq, majority32_eq]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> decide

private theorem xorLow (a b : Nat) : (a ^^^ b)%2 = a%2 ^^^ b%2 := Nat.xor_mod_two_pow (n := 1)
private theorem andLow (a b : Nat) : (a &&& b)%2 = a%2 &&& b%2 := Nat.and_mod_two_pow (n := 1)
private theorem orLow (a b : Nat) : (a ||| b)%2 = a%2 ||| b%2 := Nat.or_mod_two_pow (n := 1)

private theorem compress_eq (a b c : Nat) :
    parity a b c + 2*majority a b c = a+b+c := by
  by_cases none : a+b+c = 0
  · have za : a = 0 := by omega
    have zb : b = 0 := by omega
    have zc : c = 0 := by omega
    simp [za, zb, zc, parity, majority]
  · have high := compress_eq (a/2) (b/2) (c/2)
    have ph : parity a b c / 2 = parity (a/2) (b/2) (c/2) := by simp only [parity, Nat.xor_div_two]
    have ch : majority a b c / 2 = majority (a/2) (b/2) (c/2) := by
      simp only [majority, Nat.or_div_two, Nat.xor_div_two, Nat.and_div_two]
    have low : parity a b c % 2 + 2*(majority a b c % 2) = a%2+b%2+c%2 := by
      simp only [parity, majority, xorLow, orLow, andLow]
      rcases Nat.mod_two_eq_zero_or_one a with h|h <;>
        rcases Nat.mod_two_eq_zero_or_one b with k|k <;>
        rcases Nat.mod_two_eq_zero_or_one c with l|l <;> rw [h,k,l] <;> decide
    omega
termination_by a+b+c
decreasing_by omega

private def accumulate (a b sums carries : Nat) : Nat :=
  if b = 0 then Arithmetic.add sums carries else
    if b.testBit 0 then accumulate (a <<< 1) (b >>> 1) (parity a sums carries) (majority a sums carries <<< 1)
    else accumulate (a <<< 1) (b >>> 1) sums carries
termination_by b
decreasing_by all_goals simp_all [Nat.shiftRight_eq_div_pow]; omega

private theorem accumulate_eq (a b sums carries : Nat) :
    accumulate a b sums carries = a*b + sums + carries := by
  rw [accumulate]
  simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one, ← Nat.mod_two_eq_one_iff_testBit_zero]
  split
  · simp_all
  · have splitB : b = 2*(b/2) + b%2 := by omega
    have times : a*b = a*2*(b/2) + a*(b%2) := by
      conv => lhs; rw [splitB, Nat.mul_add]
      rw [Nat.mul_assoc]
    split
    · rename_i bit
      rw [accumulate_eq, times, bit]
      have val := compress_eq a sums carries
      simp only [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_one, Nat.mul_comm (majority ..) 2]
      omega
    · rename_i noBit
      have even : b%2 = 0 := by omega
      rw [accumulate_eq, times, even]
      simp [Nat.shiftLeft_eq]
termination_by b
decreasing_by all_goals omega

def mul (a b : Nat) := accumulate a b 0 0

theorem mul_eq (a b : Nat) : mul a b = a*b := by simp [mul, accumulate_eq]

@[csimp] theorem mul_compiled : Arithmetic.mul = mul := by
  funext a b; simp [mul_eq]

def mulInt : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (mul a b)
  | .ofNat a, .negSucc b => .negOfNat (mul a (b+1))
  | .negSucc a, .ofNat b => .negOfNat (mul (a+1) b)
  | .negSucc a, .negSucc b => .ofNat (mul (a+1) (b+1))

theorem mulInt_eq (a b : Int) : mulInt a b = a*b := by
  cases a <;> cases b <;> simp only [mulInt, mul_eq] <;> rfl

def powInt (a : Int) : Nat → Int
  | 0 => 1
  | n+1 => mulInt (powInt a n) a

theorem powInt_eq (a : Int) (n : Nat) : powInt a n = a^n := by
  induction n with
  | zero => simp [powInt]
  | succ n ih => simp [powInt, mulInt_eq, ih, Int.pow_succ]

end RegScript.NanoBase.Multiply
