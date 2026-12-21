import RegScript.RV.Emit.Split

namespace RegScript.RVEmitLiterals
open Zstd.LiteralSource

/-- On rejection, only successful fragments advance the cursor.
There is either no progress or a prefix ending on a page boundary.
The next page fragment already fails in the logical reader. -/
structure Stopped (old : ByteArray) (pending : Nat) (ss : List Segment) (emitted : ByteArray) : Prop where
  short : emitted.size < old.size+pending
  prior : emitted = old ∨ (emitted.size%2048 = 0 ∧
    ∃ rest, copy old (emitted.size-old.size) ss = some (emitted, rest))
  failed : copy old (min pending (emitted.size-old.size+(2048-emitted.size%2048))) ss = none

variable {old middle emitted : ByteArray} {pending n : Nat} {ss rest : List Segment}

theorem Stopped.first (more : 0 < pending)
    (fails : copy old (min pending (2048-old.size%2048)) ss = none) :
    Stopped old pending ss old :=
  ⟨by omega, .inl rfl, by simpa using fails⟩

theorem Stopped.prepend (step : copy old n ss = some (middle, rest))
    (size : middle.size = old.size+n) (boundary : middle.size%2048 = 0)
    (less : n < pending) (progress : middle.size ≤ emitted.size)
    (stopped : Stopped middle (pending-n) rest emitted) :
    Stopped old pending ss emitted := by
  have := stopped.short
  refine ⟨by omega, .inr ?_, ?_⟩
  · rcases stopped.prior with rfl | ⟨full, suffix, ok⟩
    · exact ⟨boundary, rest, by rw [size, Nat.add_sub_cancel_left]; exact step⟩
    · refine ⟨full, suffix, ?_⟩
      rw [show emitted.size-old.size = n+(emitted.size-middle.size) by omega,
        copy_add, step, Option.bind_some]
      exact ok
  · rw [show min pending (emitted.size-old.size+(2048-emitted.size%2048)) =
        n + min (pending-n) (emitted.size-middle.size+(2048-emitted.size%2048)) by omega,
      copy_add, step, Option.bind_some]
    exact stopped.failed

end RegScript.RVEmitLiterals
