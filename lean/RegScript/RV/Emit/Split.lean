import RegScript.ZstdLiterals

namespace RegScript.RVEmitLiterals
open Zstd.LiteralSource

theorem copy_add (old : ByteArray) (a b : Nat) (ss : List Segment) :
    copy old (a+b) ss = (copy old a ss).bind fun p => copy p.1 b p.2 := by
  induction ss generalizing old a with
  | nil =>
    by_cases empty : a = 0 <;> simp [copy, empty]
  | cons s ss ih =>
    by_cases cut : a < s.available
    · have count : min (a+b) s.available = a + min b (s.available-a) := by omega
      rw [copy, copy, Nat.min_eq_left (Nat.le_of_lt cut), count, read_append]
      simp only [bind, Option.bind_assoc]
      cases read s.source old a with
      | none => rfl
      | some pair =>
        obtain ⟨cursor, data⟩ := pair
        have less (k : Nat) : a+k < s.available ↔ k < s.available-a := by omega
        simp only [Option.bind_some, if_pos cut, pure, copy, bind, less, Nat.sub_sub,
          Nat.add_sub_add_left]
    · rw [copy, copy, Nat.min_eq_right (by omega : s.available ≤ a+b),
        Nat.min_eq_right (by omega : s.available ≤ a)]
      simp only [bind, Option.bind_assoc, Nat.lt_irrefl, if_false,
        show a+b-s.available = a-s.available+b by omega, ih]

/-- Page boundaries may cut across any literal segment. A split preserves
both the exact pending cursors and failures, including leftover bits. -/
theorem copy_split (old : ByteArray) {n remaining : Nat} (piece : n ≤ remaining)
    (ss : List Segment) :
    copy old remaining ss =
      (copy old n ss).bind fun p => copy p.1 (remaining-n) p.2 := by
  simpa only [Nat.add_sub_of_le piece] using copy_add old n (remaining-n) ss

end RegScript.RVEmitLiterals
