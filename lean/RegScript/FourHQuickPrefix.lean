import RegScript.FourHCanonical

/-! The short-code table reverses the low code bits, then fills a strided
range. The parser traverses canonical codewords most significant bit first,
whereas an integer lookahead contains the first wire bit in its low bit. -/
namespace RegScript.FourHQuickPrefix

/-- The low bit is first on the wire and highest in the canonical prefix. -/
def reverse (width word : Nat) : Nat :=
  match width with
  | 0 => 0
  | n+1 => word%2 * 2^n + reverse n (word/2)

/-- The accumulator in the native bit-reversal loop. -/
def accumulate (width word acc : Nat) : Nat :=
  match width with
  | 0 => acc
  | n+1 => accumulate n (word/2) (2*acc+word%2)

theorem accumulate_eq (width word acc : Nat) :
    accumulate width word acc = acc*2^width + reverse width word := by
  induction width generalizing word acc with
  | zero => simp [accumulate, reverse]
  | succ n ih =>
    rw [accumulate, ih, reverse, Nat.pow_succ, Nat.add_mul]
    simp [Nat.mul_comm, Nat.mul_assoc, Nat.add_assoc]

theorem reverse_lt (n word : Nat) : reverse n word < 2^n := by
  induction n generalizing word with
  | zero => simp [reverse]
  | succ n ih =>
    rw [reverse, Nat.pow_succ]
    have := ih (word/2)
    rcases Nat.mod_two_eq_zero_or_one word with h | h <;> simp [h] <;> omega

/-- Append one more wire bit to the canonical prefix. -/
theorem reverse_succ (n word : Nat) :
    reverse (n+1) word = 2 * reverse n word + word/2^n%2 := by
  induction n generalizing word with
  | zero => simp [reverse]
  | succ n ih =>
    rw [reverse, ih, reverse, Nat.mul_add, Nat.pow_succ, Nat.div_div_eq_div_mul]
    rw [Nat.mul_comm (2^n) 2]
    simp [Nat.mul_left_comm, Nat.add_assoc]

theorem reverse_mod (n word : Nat) :
    reverse n (word % 2^n) = reverse n word := by
  induction n generalizing word with
  | zero => simp [reverse]
  | succ n ih =>
    rw [reverse, reverse, Nat.pow_succ, Nat.mul_comm (2^n) 2]
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right ..), Nat.mod_mul_right_div_self, ih]

theorem reverse_involutive (n word : Nat) :
    reverse n (reverse n word) = word % 2^n := by
  induction n generalizing word with
  | zero => simp [reverse, Nat.mod_one]
  | succ n ih =>
    rw [reverse_succ n word, reverse]
    simp only [Nat.mul_add_mod_self_left, Nat.mod_mod, Nat.mul_add_div (by decide : 0 < 2),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2)), Nat.add_zero, ih, Nat.pow_succ]
    rw [Nat.mod_mul]
    ac_rfl

/-- The table fills exactly the entries for which the slow decoder observes
this canonical word. The suffix beyond its width can be arbitrary. -/
theorem filled_iff (width code key : Nat) (valid : code < 2^width) :
    (∃ step, key = accumulate width code 0 + step * 2^width) ↔ reverse width key = code := by
  rw [accumulate_eq]
  simp only [Nat.zero_mul, Nat.zero_add]
  constructor
  · rintro ⟨step, rfl⟩
    rw [← reverse_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (reverse_lt ..),
      reverse_involutive, Nat.mod_eq_of_lt valid]
  · intro h
    have hh := congrArg (reverse width) h
    rw [reverse_involutive] at hh
    exact ⟨key / 2^width, by rw [← hh, Nat.mul_comm, Nat.mod_add_div]⟩

end RegScript.FourHQuickPrefix
