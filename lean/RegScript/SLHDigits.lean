import RegScript.SLHSpec
import RegScript.SLHFields

namespace RegScript.SLH128s

theorem bits_lt (data : Bytes) (start width : Nat) : bits data start width < 2 ^ width :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

private def nibbles (node : Bytes) : List Nat := (List.range 32).map (fun i => bits node (4*i) 4)

private def remaining (digits : List Nat) : Nat := (digits.map (fun d => 15 - d)).sum

private theorem remaining_le (digits : List Nat) : remaining digits ≤ 15 * digits.length := by
  induction digits with
  | nil => decide
  | cons d rest ih =>
    change 15 - d + remaining rest ≤ 15 * (rest.length + 1)
    omega

private theorem checksum_bound (node : Bytes) : remaining (nibbles node) ≤ 480 := by
  simpa [nibbles] using remaining_le (nibbles node)

theorem wotsDigits_length (node : Bytes) : (wotsDigits node).length = 35 := by simp [wotsDigits]

theorem wotsDigits_lt (node : Bytes) : ∀ d ∈ wotsDigits node, d < 16 := by
  intro d hd
  change d ∈ nibbles node ++ [remaining (nibbles node) / 256,
    remaining (nibbles node) / 16 % 16, remaining (nibbles node) % 16] at hd
  rcases List.mem_append.mp hd with h | h
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact bits_lt node (4*i) 4
  · have hc := checksum_bound node
    generalize remaining (nibbles node) = c at h hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> omega


private theorem radix_inj (k a b : Nat) (ha : a < 16^k) (hb : b < 16^k)
    (digits : ∀ i < k, a / 16^i % 16 = b / 16^i % 16) : a = b := by
  induction k generalizing a b with
  | zero => simp at ha hb; omega
  | succ k ih =>
    have top : a / 16 = b / 16 := by
      apply ih
      · rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa only [Nat.pow_succ] using ha
      · rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa only [Nat.pow_succ] using hb
      · intro i hi
        simpa only [Nat.div_div_eq_div_mul, Nat.pow_succ', Nat.mul_comm (16^i)] using
          digits (i+1) (by omega)
    have low := digits 0 (by omega)
    simp only [Nat.pow_zero, Nat.div_one] at low
    omega

/-- The first 32 base-16 digits alone recover the 16-byte WOTS+ message. -/
theorem wotsDigits_injective {a b : Bytes} (ha : a.length = 16) (hb : b.length = 16)
    (eq : wotsDigits a = wotsDigits b) : a = b := by
  have nibble (i : Nat) (hi : i < 32) : bits a (4*i) 4 = bits b (4*i) 4 := by
    have entry := congrArg (fun (ds : List Nat) => ds[i]?) eq
    simpa [wotsDigits, List.getElem?_append, hi] using entry
  have numeric : VM.unsigned a = VM.unsigned b := by
    apply radix_inj 32
    · have h := VM.unsigned_lt a; simpa only [ha] using h
    · have h := VM.unsigned_lt b; simpa only [hb] using h
    · intro i hi
      have h := nibble (31-i) (by omega)
      have shift : 16*8 - (4*(31-i) + 4) = 4*i := by omega
      simpa only [bits, ha, hb, shift, Nat.shiftRight_eq_div_pow, Nat.pow_mul] using h
  calc a = VM.bigEndian (VM.unsigned a) 16 := by rw [← ha, VM.bigEndian_unsigned]
       _ = VM.bigEndian (VM.unsigned b) 16 := by rw [numeric]
       _ = b := by rw [← hb, VM.bigEndian_unsigned]

end RegScript.SLH128s
