import RegScript.Nano.Values.Word

namespace RegScript.NanoBase.Arithmetic

@[inline] private def high16 (a : Nat) := a >>> 16
@[inline] private def low16 (a : Nat) := a &&& 65535
@[inline] private def join16 (high low : Nat) := (high <<< 16) ||| low16 low

@[simp] private theorem high16_eq (a : Nat) : high16 a = a/65536 := by
  simp [high16, Nat.shiftRight_eq_div_pow]

@[simp] private theorem low16_eq (a : Nat) : low16 a = a%65536 :=
  Nat.and_two_pow_sub_one_eq_mod a 16

@[simp] private theorem join16_eq (high low : Nat) :
    join16 high low = low % 65536 + 65536 * high := by
  simp only [join16, low16_eq]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by exact Nat.mod_lt _ (by decide : 0 < 65536))]
  simp [Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm]

/-- A limb has sixteen data bits. Two data limbs and the incoming
carry fit in the 32 lanes of the NAND adder, including carry out. -/
private def limb (a b carry : Nat) :=
  (add32 (add32 (low16 a).toUInt32 (low16 b).toUInt32) carry.toUInt32).toNat

private theorem limb_eq (a b c : Nat) (hc : c ≤ 1) :
    limb a b c = a % 65536 + b % 65536 + c := by
  simp [limb, add32_eq, UInt32.toNat_add]
  omega

private def sum (a b carry : Nat) : Nat :=
  if a = 0 && b = 0 then carry else
    let low := limb a b carry
    join16 (sum (high16 a) (high16 b) (high16 low)) low
termination_by a+b
decreasing_by simp_all; omega

private theorem sum_eq (a b c : Nat) (hc : c ≤ 1) : sum a b c = a+b+c := by
  rw [sum]
  split
  · simp_all
  · simp only [join16_eq, high16_eq, limb_eq _ _ _ hc]
    rw [sum_eq]
    · omega
    · omega
termination_by a+b
decreasing_by simp_all; omega

def add (a b : Nat) := sum a b 0

@[simp] theorem add_eq (a b : Nat) : add a b = a+b := by simp [add, sum_eq]

/-- Each low limb subtracts by adding the one's complement and the
incoming carry. The outgoing carry means that no borrow was needed. -/
private def diff (a b carry : Nat) : Nat :=
  if a = 0 then 0 else
    let low := limb a (65535 - low16 b) carry
    join16 (diff (high16 a) (high16 b) (high16 low)) low
termination_by a
decreasing_by simp; omega

private theorem diff_eq (a b c : Nat) (hc : c ≤ 1) (ok : b+1 ≤ a+c) :
    diff a b c = a+c-(b+1) := by
  rw [diff]
  split
  · omega
  · simp only [low16_eq, high16_eq, join16_eq, limb_eq _ _ _ hc, Nat.mod_eq_of_lt (show 65535-b%65536 < 65536 by omega)]
    rw [diff_eq]
    all_goals omega
termination_by a
decreasing_by omega

/-- The last carry in the one's-complement sum is the unsigned
comparison bit. Dropping a limb consumes the same sixteen positions
from both magnitudes, including an implicit zero high limb. -/
private def noBorrow (a b carry : Nat) : Bool :=
  if a = 0 && b = 0 then carry != 0 else
    let low := limb a (65535 - low16 b) carry
    noBorrow (high16 a) (high16 b) (high16 low)
termination_by a+b
decreasing_by simp_all; omega

private theorem noBorrow_eq (a b c : Nat) (hc : c ≤ 1) :
    noBorrow a b c = decide (b+1 ≤ a+c) := by
  rw [noBorrow]
  split
  · have c01 : c = 0 ∨ c = 1 := by omega
    rcases c01 with rfl|rfl <;> simp_all
  · simp only [low16_eq, high16_eq, limb_eq _ _ _ hc, Nat.mod_eq_of_lt (show 65535-b%65536 < 65536 by omega)]
    rw [noBorrow_eq _ _ _ (by omega), decide_eq_decide]
    omega
termination_by a+b
decreasing_by simp_all; omega

def lt (a b : Nat) := !(noBorrow a b 1)

@[simp] theorem lt_eq (a b : Nat) : lt a b = decide (a < b) := by
  by_cases h : a < b <;> simp [lt, noBorrow_eq, h, show (b ≤ a) ↔ ¬a < b by omega]

def sub (a b : Nat) := if !(lt a b) then diff a b 1 else 0

@[simp] theorem sub_eq (a b : Nat) : sub a b = a-b := by
  by_cases h : a < b
  · simp [sub, h, Nat.sub_eq_zero_of_le (Nat.le_of_lt h)]
  · simp [sub, h, diff_eq _ _ _ (by decide) (by omega : b+1 ≤ a+1)]

/-- Binary multiplication. Powers of two select wires in the result. -/
def mul (a b : Nat) : Nat :=
  if b = 0 then 0 else
    let high := (mul a (b/2)) <<< 1
    if b % 2 = 1 then add high a else high
termination_by b
decreasing_by omega

@[simp] theorem mul_eq (a b : Nat) : mul a b = a*b := by
  rw [mul]
  split
  · simp_all
  · rw [mul_eq, Nat.shiftLeft_eq, Nat.pow_one]
    have splitBits : b = b/2*2 + b%2 := by omega
    conv => rhs; rw [splitBits, Nat.mul_add, ← Nat.mul_assoc]
    split <;> rename_i h
    · simp [h]
    · simp [show b % 2 = 0 by omega]
termination_by b
decreasing_by omega

/-- Binary long division maintains a reduced remainder after each bit.
The quotient and remainder have the same zero-divisor convention as Nat. -/
def divMod (a d : Nat) : Nat × Nat :=
  if d = 0 then (0, a) else if lt a d then (0,a) else
    let (q,r) := divMod (a/2) d
    let next := (r <<< 1) + (a % 2)
    if lt next d then (q <<< 1, next) else ((q <<< 1) + 1, sub next d)
termination_by a
decreasing_by simp_all; omega

theorem divMod_eq (a d : Nat) : divMod a d = (a/d, a%d) := by
  rw [divMod]
  simp only [lt_eq, decide_eq_true_eq]
  split
  · simp_all
  · split
    · simp [Nat.div_eq_of_lt ‹a < d›, Nat.mod_eq_of_lt ‹a < d›]
    · rw [divMod_eq]
      simp only [Nat.shiftLeft_eq, Nat.pow_one, sub_eq]
      have hd : 0 < d := by omega
      have remLt := Nat.mod_lt (a/2) hd
      have combine := Nat.div_add_mod (a/2) d
      have finish (q r : Nat) (eqn : r + d*q = a) (bound : r < d) :
          (q,r) = (a/d, a%d) := by
        subst a
        simp [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt bound, Nat.mod_eq_of_lt bound]
      split
      · apply finish
        · rw [← Nat.mul_assoc]; omega
        · assumption
      · apply finish
        · rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]; omega
        · omega
termination_by a
decreasing_by omega

private def signedDiff (m n : Nat) : Int :=
  match sub n m with
  | 0 => .ofNat (sub m n)
  | k+1 => .negSucc k

private theorem signedDiff_eq (a b : Nat) : signedDiff a b = Int.subNatNat a b := by
  simp only [signedDiff, sub_eq, Int.subNatNat]; cases b-a <;> rfl

def addInt : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (add a b)
  | .ofNat a, .negSucc b => signedDiff a (b+1)
  | .negSucc a, .ofNat b => signedDiff b (a+1)
  | .negSucc a, .negSucc b => .negSucc (add a b + 1)

theorem addInt_eq (a b : Int) : addInt a b = a+b := by
  cases a <;> cases b <;> simp only [addInt, add_eq, signedDiff_eq] <;> rfl

def mulInt : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (mul a b)
  | .ofNat a, .negSucc b => .negOfNat (mul a (b+1))
  | .negSucc a, .ofNat b => .negOfNat (mul (a+1) b)
  | .negSucc a, .negSucc b => .ofNat (mul (a+1) (b+1))

theorem mulInt_eq (a b : Int) : mulInt a b = a*b := by
  cases a <;> cases b <;> simp only [mulInt, mul_eq] <;> rfl

def modInt (a d : Int) : Int :=
  match a with
  | .ofNat n => .ofNat (divMod n d.natAbs).2
  | .negSucc n => signedDiff d.natAbs ((divMod n d.natAbs).2+1)

theorem modInt_eq (a d : Int) : modInt a d = a%d := by
  cases a <;> cases d <;> simp only [modInt, divMod_eq, signedDiff_eq] <;> rfl

def powInt (a : Int) : Nat → Int
  | 0 => 1
  | n+1 => mulInt (powInt a n) a

theorem powInt_eq (a : Int) (n : Nat) : powInt a n = a^n := by
  induction n with
  | zero => simp [powInt]
  | succ n ih => simp [powInt, mulInt_eq, ih, Int.pow_succ]

end RegScript.NanoBase.Arithmetic
