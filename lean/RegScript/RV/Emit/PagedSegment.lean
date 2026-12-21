import RegScript.RV.Emit.PagedBody
import RegScript.RV.Emit.PagedNext
import RegScript.RV.Copy.StreamLoop

namespace RegScript.RVEmitLiterals
open RV64 Zstd
open RVCopyLiterals (NextState nextAvail nextMem Unwritten segmentRead startMem Appended Window
  group_fields StreamLoop)

set_option maxRecDepth 16384
set_option maxHeartbeats 850000

/-- The continuation observes the branch destination as the result of
the copy. Both paths must keep the original fragment length in x20. -/
def pagedLoop (r : Registers) (sp out lit remaining n : Nat) : StreamLoop where
  run := execute rv code
  loopPC := 98
  endPC := fun ok => if ok then 206 else 347
  result := fun _ t => t 20 = n
  ready := fun s => PagedReady r s sp out lit remaining n
  frame := Loop r sp out lit remaining
  keep := fun ready => ready.loop
  done := fun ready => ready.piece

theorem drive_paged_segment {r : Registers} {sp out lit remaining n : Nat} :
    (pagedLoop r sp out lit remaining n).Segment lit (r 10) := by
  intro s mem tree input base work dst stream pending avail segment left bits k fuel old
    start record index more live needed bound total width segmentAt separate streamAt leftAt
    bitsAt w budget count next
  dsimp only [pagedLoop] at start ⊢
  obtain ⟨i, u, a, slack, loop, piece, outside, result⟩ :=
    drive_paged_body (k := k+17) (fuel := fuel) old start record index more live needed bound total
      streamAt leftAt bitsAt w (by omega)
  have intact (p : Nat) (away : Unwritten lit stream dst count p) : a p = mem p :=
    (outside p away.1).trans (startMem.outside p away.2.1 away.2.2.2)
  simp only [segmentRead]
  cases decode : grouped (prepareTable tree.runs) tree.log input bits old (min pending avail) with
  | none =>
    rw [decode] at result
    exact ⟨i, u, a, by omega, intact, result, loop, piece⟩
  | some pair =>
    obtain ⟨bitsLeft, output⟩ := pair
    rw [decode] at result
    obtain ⟨ran, target, request, pos, size, atEnd, appended⟩ := result
    obtain ⟨idx, seg, available, last, _⟩ := group_fields index bound total streamAt segmentAt
      separate (fun p dstAway bitsAway => outside p ⟨dstAway, bitsAway⟩) atEnd
    have state : NextState (Site.project .paged u) a lit stream pending count (avail-count)
        segment (left-count) bitsLeft :=
      ⟨loop.ptr, pos, request, size, record, index,
        Nat.min_le_left .., by omega, by omega, width, by omega, idx, seg, available, last, atEnd⟩
    by_cases ok : avail-min pending avail ≠ 0 ∨ bitsLeft = 0
    · obtain ⟨j, t, fuel', run, avail', keep⟩ := drive_paged_next (s := u) (i-13) state ok
      rw [show i-13+13 = i by omega] at run
      let after := nextMem a lit stream (avail-count) segment (left-count)
      have stable (p : Nat) (away : Unwritten lit stream dst count p) : after p = mem p :=
        (nextMem.outside p away.2.2.1 away.2.2.2).trans (intact p away)
      obtain ⟨cur, width', left', total', bits'⟩ := state.fields
      have ready : PagedReady r t sp out lit remaining n (dst+count) pending next :=
        ⟨loop.keep (fun l _ stable _ => keep l (by simp [volatile] at stable; simp; omega)),
          (keep 20 (by decide)).trans piece, (keep 10 (by decide)).trans target,
          (keep 11 (by decide)).trans request, avail'⟩
      obtain ⟨v, step, done⟩ := drive_paged_latch (j-2) ready ((keep 12 (by decide)).trans size)
        (Nat.min_le_left ..) (by omega)
      rw [show j-2+2 = j by omega] at step
      simp only [if_pos ok]
      rw [step] at run
      refine ⟨j-2, v, after, by omega, stable, ran.trans run, done, cur, width', left', total',
        bits', appended.same ?_⟩
      intro p hp
      exact nextMem.outside _ (by omega) (by omega)
    · obtain ⟨t, run, keep⟩ := drive_paged_leftover (s := u) (i-4) state (by omega) (by omega)
      rw [show i-4+4 = i by omega] at run
      simp only [if_neg ok]
      refine ⟨i-4, t, a, by omega, intact, ran.trans run, loop.keep ?_,
        (keep 20 (by decide)).trans piece⟩
      intro l _ stable _
      exact keep l (by simp [volatile] at stable; simp; omega)

end RegScript.RVEmitLiterals
