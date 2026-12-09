import RegScript.PolicyNumber

namespace RegScript.PolicyNumber

/-- A magnitude may have a zero high digit only to protect the preceding
digit's sign bit. This is the physical last-byte test used by timelock. -/
def minimal (xs : Bytes) : Bool :=
  match xs.reverse with
  | [] => true
  | top :: rest => top.toNat % 128 != 0 || rest.head?.any (fun b => 128 ≤ b.toNat)

private def magnitude : Bytes → Nat
  | [] => 0
  | [b] => b.toNat % 128
  | a :: b :: bs => a.toNat + 256 * magnitude (b :: bs)

private def sign (xs : Bytes) : Bool := xs.reverse.head?.any (fun b => 128 ≤ b.toNat)

private theorem strip_low (a b c : UInt8) (xs : Bytes) :
    minimal (a :: b :: c :: xs) = minimal (b :: c :: xs) := by
  simp only [minimal,List.reverse_cons,List.append_assoc]
  cases xs.reverse with
  | nil => rfl
  | cons x rest => cases rest <;> rfl

private theorem sign_low (a b : UInt8) (xs : Bytes) : sign (a :: b :: xs) = sign (b :: xs) := by
  simp only [sign,List.reverse_cons,List.append_assoc]
  cases xs.reverse <;> rfl

private def foldMagnitude (bs : Bytes) : Nat :=
  match bs.reverse with
  | [] => 0
  | top :: rest => rest.foldl (fun n b => n * 256 + b.toNat) (top.toNat % 128)

private theorem magnitude_eq (bs : Bytes) : foldMagnitude bs = magnitude bs := by
  induction bs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest =>
      rw [foldMagnitude,List.reverse_cons]
      cases rev : (b :: rest).reverse with
      | nil => simp at rev
      | cons t tail =>
        simp only [List.cons_append,List.foldl_append,List.foldl_cons,List.foldl_nil,magnitude]
        rw [← ih]
        simp [foldMagnitude,rev,Nat.mul_comm,Nat.add_comm]

private theorem decode_parts (xs : Bytes) :
    decode xs = if sign xs then -(magnitude xs : Int) else (magnitude xs : Int) := by
  rw [← magnitude_eq]
  unfold decode foldMagnitude sign
  cases xs.reverse <;> simp

private theorem prepend_digit (b : UInt8) (n : Nat) (pos : 0 < n) (negative : Bool) :
    encodeMagnitude (b.toNat + 256 * n) negative = b :: encodeMagnitude n negative := by
  rw [encodeMagnitude.eq_def]
  have cap := b.toNat_lt
  have low : (b.toNat + 256 * n).toUInt8 = b := by
    apply UInt8.toNat_inj.mp
    change (b.toNat + 256 * n) % 256 = b.toNat
    omega
  simp [show ¬ b.toNat + 256*n < 128 by omega,show ¬ b.toNat + 256*n < 256 by omega,
    low, show (b.toNat + 256*n) / 256 = n by omega]

private theorem digit_enc (b : UInt8) :
    encodeMagnitude (b.toNat % 128) (decide (128 ≤ b.toNat)) = [b] := by
  have all : ∀ i : Fin 256, encodeMagnitude (i.val % 128) (decide (128 ≤ i.val)) = [i.val.toUInt8] := by
    decide +kernel
  simpa using all ⟨b.toNat,b.toNat_lt⟩

private theorem sign_byte (b : UInt8) (zero : b.toNat % 128 = 0) :
    (if 128 ≤ b.toNat then (0x80 : UInt8) else 0) = b := by
  have cap := b.toNat_lt
  split <;> apply UInt8.toNat_inj.mp <;> simp <;> omega

private theorem canonical {xs : Bytes} (ok : minimal xs = true) (nonempty : xs ≠ []) :
    0 < magnitude xs ∧ encodeMagnitude (magnitude xs) (sign xs) = xs := by
  induction xs with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp [minimal] at ok
      exact ⟨by change 0 < a.toNat % 128; omega, digit_enc a⟩
    | cons b tail =>
      rw [magnitude, sign_low]
      by_cases good : minimal (b :: tail) = true
      · obtain ⟨pos, enc⟩ := ih good (by simp)
        exact ⟨by omega, by rw [prepend_digit _ _ pos, enc]⟩
      · cases tail with
        | cons c more => rw [strip_low] at ok; contradiction
        | nil =>
          simp [minimal] at good ok
          have high : 128 ≤ a.toNat := by omega
          have cap := a.toNat_lt
          have signEq := sign_byte b good
          simp only [magnitude,good,Nat.mul_zero,Nat.add_zero]
          refine ⟨by omega, ?_⟩
          rw [encodeMagnitude.eq_def]
          simp [Nat.not_lt.mpr high,cap,sign,signEq]

private theorem preserve_cons (b : UInt8) {xs : Bytes} (nonempty : xs ≠ []) (ok : minimal xs = true) :
    minimal (b :: xs) = true := by
  cases xs with
  | nil => contradiction
  | cons x tail =>
    cases tail with
    | nil => simp [minimal] at ok ⊢; exact .inl ok
    | cons y ys => rwa [strip_low]

private theorem minimal_magnitude (n : Nat) (sgn : Bool) (positive : 0 < n) :
    minimal (encodeMagnitude n sgn) = true ∧ encodeMagnitude n sgn ≠ [] := by
  rw [encodeMagnitude.eq_def]
  by_cases low : n < 128
  · rw [if_pos low]
    cases sgn <;> simp [minimal]
    all_goals
      have all : ∀ k : Fin 128, 0 < k.val → (k.val.toUInt8 ||| 128).toNat % 128 ≠ 0 := by decide +kernel
      first | omega | exact all ⟨n,low⟩ positive
  · rw [if_neg low]
    by_cases byte : n < 256
    · rw [if_pos byte]
      cases sgn <;> simp [minimal,UInt8.toNat_ofNat_of_lt' byte] <;> omega
    · rw [if_neg byte]
      obtain ⟨tail, ne⟩ := minimal_magnitude (n/256) sgn (by omega)
      exact ⟨preserve_cons _ ne tail, by simp⟩
termination_by n
decreasing_by omega

theorem minimal_encode (x : Int) : minimal (encode x) = true := by
  unfold encode
  split
  · rfl
  · exact (minimal_magnitude _ _ (Int.natAbs_pos.mpr (by assumption))).1

/-- The physical high-digit guard is equivalent to canonical Script-number
re-encoding, for every length and both signs including negative zero. -/
theorem minimal_iff (xs : Bytes) : minimal xs = true ↔ encode (decode xs) = xs := by
  constructor
  · intro ok
    by_cases empty : xs = []
    · subst xs; rfl
    obtain ⟨positive, enc⟩ := canonical ok empty
    rw [decode_parts]
    cases sgn : sign xs <;> simp [encode, sgn, Nat.ne_of_gt positive, positive] at enc ⊢ <;> exact enc
  · intro eq
    rw [← eq]
    exact minimal_encode _

end RegScript.PolicyNumber
