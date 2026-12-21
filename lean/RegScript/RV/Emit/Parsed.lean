import RegScript.RV.Emit.Source
import RegScript.RV.Copy.Wire

namespace RegScript.RVEmitLiterals
open RV64 Zstd Zstd.LiteralSource
open RVCopyLiterals (loaded_wire marker drain_marker)

variable {m : RAM} {sp out lit base cap header n : Nat} {ss : List Segment}

theorem Loaded.remaining (loaded : Loaded m sp out lit base cap header n ss) :
    LiteralSource.remaining ss = n := by
  cases loaded with
  | empty _ => rfl
  | plain _ _ _ | repeated _ _ => simp [LiteralSource.remaining]
  | coded h => exact h.cursors.remaining

/-- Even zero-count segments must pass the end-of-stream check. -/
theorem copy_full (old : ByteArray) (segments : List Segment) :
    copy old (remaining segments) segments = (drain old segments).map (·, []) := by
  induction segments generalizing old with
  | nil => rfl
  | cons s ss ih =>
    have total : remaining (s :: ss) = s.available + remaining ss := rfl
    rw [total, copy, drain, Nat.min_eq_right (by omega), Nat.add_sub_cancel_left]
    cases LiteralSource.read s.source old s.available with
    | none => rfl
    | some pair =>
      obtain ⟨cursor, data⟩ := pair
      by_cases done : finished cursor
      · simp [guard, done, ih]
      · simp [guard, done, failure]

/-- The loader can validate the fourth Huffman stream's stop bit without
installing a cursor when the first three streams supply all symbols. -/
inductive EndStream : Option Huffman → List Segment → Prop where
  | empty {next} : EndStream next []
  | checked {tree : Huffman} (filled : Filled tree) (last : Option ByteArray) :
      EndStream (some tree) (marker tree last)

/-- The paged request for all loaded literals agrees with the wire reader,
including failure, the next Huffman table and the unread payload. -/
theorem Loaded.wire {payload tail : ByteArray} {limit : Nat} {prior next : Option Huffman}
    {suffix : List Segment} (loaded : Loaded m sp out lit base cap header n ss)
    (extra : EndStream next suffix)
    (parsed : LiteralSource.load payload limit prior = some (ss ++ suffix, next, tail)) :
    wireReadLiterals bitRead payload limit prior =
      (LiteralSource.copy .empty n ss).map fun p => (p.1, next, tail) := by
  rw [loaded_wire parsed, ← loaded.remaining, copy_full]
  cases extra with
  | empty => rw [List.append_nil, Option.map_map]; rfl
  | checked filled last => rw [drain_marker filled, Option.map_map]; rfl

end RegScript.RVEmitLiterals
