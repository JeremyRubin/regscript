import RegScript.Nano.Directory.Cursor

namespace RegScript.NanoBase.DirectoryCursor

/-- Decode a backed prefix. A field crossing the end of that prefix
is rejected even when scratch contains a valid continuation byte. -/
def limit (all : Nat) (keep : Nat) (p : Nat × List UInt8) : Option (Nat × List UInt8) :=
  let consumed := all - p.2.length
  if consumed ≤ keep then some (p.1,p.2.take (keep-consumed)) else none

private theorem digits_limit (k : Nat) (wire : List UInt8) (n : Nat) (fit : n ≤ wire.length) :
    ReleaseBatch.readDigits k (wire.take n) =
      (ReleaseBatch.readDigits k wire).bind (limit wire.length n) := by
  induction k generalizing wire n with
  | zero => rfl
  | succ k ih =>
    cases wire with
    | nil => simp [ReleaseBatch.readDigits]
    | cons b bs =>
      by_cases small : b.toNat<128
      · cases n <;> simp [ReleaseBatch.readDigits,small,limit]
      · cases nested : ReleaseBatch.readDigits k bs with
        | none =>
          cases n with
          | zero => simp [ReleaseBatch.readDigits,small,nested]
          | succ n =>
            have prefixRead := ih bs n (by simp_all)
            simp [ReleaseBatch.readDigits,small,nested,prefixRead]
        | some pair =>
          obtain ⟨v,rest⟩ := pair
          have rem := ReleaseBatch.digits_suffix nested
          have bound := rem.length_le
          by_cases positive : 0<v
          · cases n with
            | zero => simp [ReleaseBatch.readDigits,small,nested,positive,limit,guard] <;> omega
            | succ n =>
              have prefixRead := ih bs n (by simpa using fit)
              by_cases room : bs.length-rest.length ≤ n
              · simp [ReleaseBatch.readDigits,small,nested,positive,limit,room,guard] at prefixRead ⊢
                rw [prefixRead]
                simp [positive]; omega
              · simp [ReleaseBatch.readDigits,small,nested,positive,limit,room,guard] at prefixRead ⊢
                simp [prefixRead]; omega
          · cases n with
            | zero => simp [ReleaseBatch.readDigits,small,nested,positive,guard,failure]
            | succ n =>
              have prefixRead := ih bs n (by simpa using fit)
              by_cases room : bs.length-rest.length ≤ n <;>
                simp [ReleaseBatch.readDigits,small,nested,positive,limit,room,guard,failure] at prefixRead ⊢ <;>
                simp [prefixRead] <;> omega

theorem u32_limit (wire : List UInt8) (keep : Nat) (fit : keep ≤ wire.length) :
    ReleaseBatch.u32 (wire.take keep) = (ReleaseBatch.u32 wire).bind (limit wire.length keep) := by
  unfold ReleaseBatch.u32
  rw [digits_limit _ _ _ fit]
  cases parsed : ReleaseBatch.readDigits 5 wire with
  | none => rfl
  | some pair =>
    obtain ⟨v,rest⟩ := pair
    by_cases enough : wire.length-rest.length ≤ keep <;> by_cases good : v < 2^32 <;> simp [limit,enough,Option.filter_some,good]

end RegScript.NanoBase.DirectoryCursor
