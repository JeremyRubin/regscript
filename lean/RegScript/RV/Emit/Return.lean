import RegScript.RV.Emit.Streams
import RegScript.RV.Emit.Area

namespace RegScript.RVEmitLiterals
open RV64 Zstd
open RVCopyLiterals (TableMemory Cursors Lane Appended Remainder)

set_option maxRecDepth 16384
set_option maxHeartbeats 750000

/-- The contiguous path writes the entire requested position before
decoding. It stays advanced on either kind of stream failure, even
though only a prefix of the destination may have been written. -/
theorem drive_coded {r : Registers} {m : RAM} {tree : Huffman} {ls : List Lane}
    {sp out lit base pos n kind work stream avail segment left : Nat} (old : ByteArray)
    (h : CodedInput r m sp out lit base pos n kind work ls)
    (table : TableMemory m tree (r 10) work)
    (cursors : Cursors m sp lit (base+pos) n segment stream left avail ls)
    (needed : n ≤ left) (total : left < 2^31) (width : segment < 2^31)
    (compressed : kind = 2 ∨ kind = 3)
    (streamAt : readLE m 4 (lit+80) = stream) (leftAt : readLE m 4 (lit+12) = left)
    (segmentAt : readLE m 4 (lit+84) = segment) (availAt : readLE m 4 (lit+88) = avail) :
    let run := (linked emitLiteralsBytes (16+174*n+37) r).drive m
    readLE run.2 4 (out+8) = pos+n ∧
    TableMemory run.2 tree (r 10) work ∧ readLE run.2 4 (lit+8) = kind ∧
      match LiteralSource.copy old n (ls.map (Lane.literal tree)) with
      | none => Returned r 0 run.1
      | some (output, rest) => Returned r 1 run.1 ∧ readLE run.2 4 (lit+12) = left-n ∧
          Appended old output run.2 (base+pos) n ∧
          Remainder run.2 tree sp lit (base+pos+n) 0 segment (left-n) rest := by
  have positive := h.positive
  have available : avail < 2^31 := by
    cases cursors with
    | nil => omega
    | cons _ bound _ => omega
  obtain ⟨s, entry, start⟩ := drive_coded_start (16+174*n) h.toContiguous h.layout.record
    h.awayLit h.outputLit compressed availAt available
  obtain ⟨j, t, a, slack, frame, steps, kept, answer⟩ :=
    drive_streams (k := 16) (fuel := 16+174*n) old start h.layout (Nat.le_refl _)
      (h.table table) (h.cursors cursors) positive needed total width
      ((h.read 84 (by decide)).trans segmentAt) ((h.read 80 (by decide)).trans streamAt)
      ((h.read 12 (by decide)).trans leftAt) (Nat.le_refl _)
  obtain ⟨saved, position, preserved, tag⟩ := h.finish table kept
  have result : t 20 < 2^64 := by
    cases eq : LiteralSource.copy old n (ls.map (Lane.literal tree)) with
    | none => rw [eq] at answer; rw [answer]; decide
    | some pair =>
      obtain ⟨output, rest⟩ := pair
      rw [eq] at answer
      rw [answer.1]
      decide
  have finish := drive_leave (k := j-16) h.stack frame rfl result saved
  dsimp only
  rw [entry, steps, show j = j-16+16 by omega, finish.2]
  refine ⟨position, preserved, tag, ?_⟩
  have ret := finish.1
  cases spec : LiteralSource.copy old n (ls.map (Lane.literal tree)) with
  | none =>
    rw [spec] at answer
    rw [answer] at ret
    exact ret
  | some pair =>
    obtain ⟨output, rest⟩ := pair
    rw [spec] at answer
    obtain ⟨ok, count, bytes, suffix⟩ := answer
    rw [ok] at ret
    rw [Nat.sub_self] at suffix
    exact ⟨ret, count, bytes, suffix⟩

end RegScript.RVEmitLiterals
