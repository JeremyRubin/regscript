import RegScript.RV.Emit.Parsed
import RegScript.RV.Emit.Stop

namespace RegScript.RVEmitLiterals
open Zstd Zstd.LiteralSource RVCopyLiterals

variable {tree : Option Huffman} {suffix : List Segment}

theorem EndStream.count (endOk : EndStream tree suffix) (ss : List Segment) :
    remaining (ss ++ suffix) = remaining ss := by
  cases endOk with
  | empty => rw [List.append_nil]
  | checked _ last => cases last <;> simp [remaining, marker]

/-- The reference parser retains the checked marker. Including it
cannot change the bytes or failure of any literal request. -/
theorem EndStream.copy_eq (endOk : EndStream tree suffix) (ss : List Segment)
    (old : ByteArray) (n : Nat) :
    (copy old n (ss ++ suffix)).map Prod.fst = (copy old n ss).map Prod.fst := by
  induction ss generalizing old n with
  | nil =>
    cases endOk with
    | empty => rfl
    | checked filled last =>
      cases last with
      | none => rfl
      | some input =>
        simp [marker, copy, LiteralSource.read, guard, filled.1, grouped_eq _ _ _ _ _ _ filled.1,
          scalar, finished]
  | cons s ss ih =>
    rw [List.cons_append, copy, copy]
    cases LiteralSource.read s.source old (min n s.available) with
    | none => rfl
    | some pair =>
      obtain ⟨cursor, data⟩ := pair
      by_cases short : min n s.available < s.available
      · simp [short]
      by_cases done : finished cursor
      · simpa [short, guard, done] using ih data (n-min n s.available)
      simp [short, guard, done, failure]

theorem Stopped.append_end {old emitted : ByteArray} {n : Nat} {ss : List Segment}
    (stop : Stopped old n ss emitted) (endOk : EndStream tree suffix) :
    Stopped old n (ss ++ suffix) emitted := by
  refine ⟨stop.short, ?_, ?_⟩
  · rcases stop.prior with eq | ⟨boundary, rest, copied⟩
    · exact .inl eq
    have eq := endOk.copy_eq ss old (emitted.size-old.size)
    rw [copied] at eq
    right
    refine ⟨boundary, ?_⟩
    cases h : copy old (emitted.size-old.size) (ss ++ suffix) with
    | none => rw [h] at eq; contradiction
    | some pair =>
      obtain ⟨out, left⟩ := pair
      rw [h] at eq
      have : out = emitted := Option.some.inj eq
      rw [this]
      exact ⟨left, rfl⟩
  have eq := endOk.copy_eq ss old (min n (emitted.size-old.size+(2048-emitted.size%2048)))
  rw [stop.failed] at eq
  exact Option.map_eq_none_iff.mp eq

end RegScript.RVEmitLiterals
