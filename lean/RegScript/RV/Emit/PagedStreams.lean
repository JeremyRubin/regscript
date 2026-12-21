import RegScript.RV.Emit.PagedSegment

namespace RegScript.RVEmitLiterals
open RV64 Zstd
open RVCopyLiterals (StreamLoop TableMemory Lane Layout Cursors Appended LiveSuffix)

set_option maxRecDepth 16384

/-- The page boundary and current stream boundary need not coincide.
Run one nonempty page fragment across as many streams as it consumes.
The physical PC distinguishes the advance and failure paths. -/
theorem drive_paged_streams {r s : Registers} {m : RAM} {tree : Huffman} {ls : List Lane}
    {sp out lit remaining n work dst stream avail segment left k fuel : Nat} (old : ByteArray)
    (loop : Loop r sp out lit remaining s) (piece : s 20 = n) (target : s 10 = dst)
    (layout : Layout sp lit (r 10) work dst n) (table : TableMemory m tree (r 10) work)
    (cursors : Cursors m sp lit dst n segment stream left avail ls)
    (more : 0 < n) (needed : n ≤ left) (total : left < 2^31) (width : segment < 2^31)
    (segmentAt : readLE m 4 (lit+84) = segment) (availAt : readLE m 4 (lit+88) = avail)
    (streamAt : readLE m 4 (lit+80) = stream) (leftAt : readLE m 4 (lit+12) = left)
    (budget : k+174*n+3 ≤ fuel) :
    let spec := LiteralSource.copy old n (ls.map (Lane.literal tree))
    ∃ j t after, k ≤ j ∧ Loop r sp out lit remaining t ∧ t 20 = n ∧
      (execute rv code fuel 92 s).drive m =
        (execute rv code j (if spec.isSome then 206 else 347) t).drive after ∧
      (∀ p, (p < dst ∨ dst+n ≤ p) → (p < lit+12 ∨ lit+92 ≤ p) → after p = m p) ∧
      ∀ output rest, spec = some (output, rest) →
        readLE after 4 (lit+12) = left-n ∧ Appended old output after dst n ∧
        LiveSuffix after tree sp lit (dst+n) 0 segment (left-n) ls rest := by
  have available : avail < 2^31 := by
    cases cursors with
    | nil => omega
    | cons _ bound _ => omega
  obtain ⟨u, begin', ready, size, dest, pending, loaded⟩ :=
    drive_paged_coded (fuel-3) loop piece target layout.record (by omega) available availAt
  rw [show fuel-3+3 = fuel by omega] at begin'
  have start : PagedReady r u sp out lit remaining n dst n avail :=
    ⟨ready, size, dest, pending, loaded⟩
  have step : (pagedLoop r sp out lit remaining n).Segment lit (r 10) :=
    @drive_paged_segment r sp out lit remaining n
  obtain ⟨j, t, a, ge, registers, run, intact, result⟩ :=
    StreamLoop.drive (sp := sp) step (k := k) (fuel := fuel-3) old start layout (Nat.le_refl _)
      table cursors more needed total width segmentAt streamAt leftAt (by omega)
  dsimp only [pagedLoop] at run result
  intro spec
  refine ⟨j, t, a, ge, registers, ?_, begin'.trans run, intact, ?_⟩
  · cases h : LiteralSource.copy old n (ls.map (Lane.literal tree)) with
    | none => rw [h] at result; exact result
    | some p => obtain ⟨output, rest⟩ := p; rw [h] at result; exact result.1
  · intro output rest ok
    unfold spec at ok
    rw [ok, Nat.sub_self] at result
    exact result.2

end RegScript.RVEmitLiterals
