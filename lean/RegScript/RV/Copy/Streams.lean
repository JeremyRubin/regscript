import RegScript.RV.Copy.StreamLoop

namespace RegScript.RVCopyLiterals
open RV64 Zstd

private abbrev copyLoop (r : Registers) (sp f lit : Nat) : StreamLoop where
  run := execute rv code
  loopPC := 55
  endPC := fun _ => 154
  result := fun ok t => t 10 = ok.toNat
  ready := fun s => Ready r s sp f lit
  frame := Frame r sp
  keep := fun ready => ready.cursor.frame
  done := fun ready => ready.flag

private theorem copy_segment {r : Registers} {sp f lit : Nat} :
    (copyLoop r sp f lit).Segment lit f := by
  intro s m tree input base work dst stream pending avail segment left bits k fuel old
  exact drive_segment old

/-- Execute a request that may cross stream boundaries. Starting at
the loop head, the only possible exit is the shared epilogue. A failed
request may already have written part of its destination. -/
theorem drive_streams {s r : Registers} {m : RAM} {tree : Huffman} {ls : List Lane}
    {sp f work lit dst capacity n stream avail segment left k fuel : Nat} (old : ByteArray)
    (start : Ready r s sp f lit dst n avail) (layout : Layout sp lit f work dst capacity)
    (fits : n ≤ capacity)
    (table : TableMemory m tree f work)
    (cursors : Cursors m sp lit dst capacity segment stream left avail ls)
    (more : 0 < n) (needed : n ≤ left) (total : left < 2^31) (width : segment < 2^31)
    (segmentAt : readLE m 4 (lit+84) = segment)
    (streamAt : readLE m 4 (lit+80) = stream) (leftAt : readLE m 4 (lit+12) = left)
    (budget : k+174*n ≤ fuel) :
    ∃ j t after, k ≤ j ∧ Frame r sp t ∧
      (execute rv code fuel 55 s).drive m = (execute rv code j 154 t).drive after ∧
      (∀ p, (p < dst ∨ dst+n ≤ p) → (p < lit+12 ∨ lit+92 ≤ p) → after p = m p) ∧
      match LiteralSource.copy old n (ls.map (Lane.literal tree)) with
      | none => t 10 = 0
      | some (output, rest) => t 10 = 1 ∧ readLE after 4 (lit+12) = left-n ∧
          Appended old output after dst n ∧
          Remainder after tree sp lit (dst+n) (capacity-n) segment (left-n) rest := by
  obtain ⟨j, t, a, le, frame, run, kept, model⟩ :=
    StreamLoop.drive (copy_segment (r := r) (sp := sp)) old start layout fits table cursors
      more needed total width segmentAt streamAt leftAt budget
  refine ⟨j, t, a, le, frame, run, kept, ?_⟩
  cases answer : LiteralSource.copy old n (ls.map (Lane.literal tree)) with
  | none => rw [answer] at model; exact model
  | some pair =>
    obtain ⟨output, rest⟩ := pair
    rw [answer] at model
    obtain ⟨ok, debit, bytes, suffix⟩ := model
    exact ⟨ok, debit, bytes, suffix.remainder⟩

end RegScript.RVCopyLiterals
