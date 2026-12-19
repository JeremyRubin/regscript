import RegScript.ZstdPlan
import RegScript.ZstdReadPlan

/-! For fixed P2 block bytes, changing the choice tape only changes
the answer at a match source check. Successful decodes keep every
byte, distance and sequence boundary. -/
namespace RegScript.Zstd.Native

open ZstdBounds (Sequence sequences block)

def accepts (slot : Nat → Nat) (m : PlannedMatch) :=
  checkBytes slot m.start m.step.distance m.step.length

private theorem copy_again {old out d n made}
    (ok : arrayCopy (some old) out d n = some made) (slot : Nat → Nat) :
    arrayCopy (some slot) out d n = if checkBytes slot out.size d n then some made else none := by
  simp [arrayCopy, guard, Option.bind_eq_some_iff] at ok
  obtain ⟨safe, _, rfl⟩ := ok
  have safe' : guarded (some slot) out d n := safe
  simp [arrayCopy, guard, safe', checkPieces_eq _ _ _ _ safe.2.1]
  split <;> rfl

private theorem render_again {old lit out i steps result window room}
    (ok : render arrayCopy (some old) lit out i steps = some result)
    (done : (sequences window out.size (lit.size-i) room steps steps.length).complete)
    (slot : Nat → Nat) :
    ∃ good : Bool,
      render arrayCopy (some slot) lit out i steps = (if good then some result else none) ∧
      ∀ after, (locate out.size (lit.size-i) after steps).all (accepts slot) =
        (good && (after result.size).all (accepts slot)) := by
  induction steps generalizing out i room with
  | nil =>
    simp only [render, Option.some.injEq] at ok
    subst result
    refine ⟨true, rfl, fun after => ?_⟩
    simp [locate]
  | cons s rest ih =>
    simp only [render, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨made, copied, rendered⟩ := ok
    have len := arrayCopy_size copied
    rw [Array.size_append, Array.size_extract] at len
    simp only [List.length_cons, sequences] at done
    split at done
    · contradiction
    split at done
    · contradiction
    have size : made.size = out.size + s.literals + s.length := by omega
    have left : lit.size - (i+s.literals) = lit.size - i - s.literals := by omega
    obtain ⟨good, tail, checks⟩ := ih (room := room-s.length) rendered (by
      rw [size, left, Nat.add_assoc out.size]
      exact done)
    refine ⟨accepts slot ⟨out.size,s⟩ && good, ?_, ?_⟩
    · rw [render, copy_again copied]
      simp only [Array.size_append, Array.size_extract, accepts, PlannedMatch.start]
      rw [show min (i+s.literals) lit.size - i = s.literals by omega]
      by_cases valid : checkBytes slot (out.size+s.literals) s.distance s.length <;>
        simp [valid, tail]
    · intro after
      rw [size, left] at checks
      rw [locate, List.all_cons, checks, Bool.and_assoc]

theorem run_again {old window input c out left fuel result}
    (ok : runBlocks executable (some old) window input c out left fuel = some result)
    (slot : Nat → Nat) :
    runBlocks executable (some slot) window input c out left fuel =
      if (locateBlocks out.size result.trace).all (accepts slot) then some result else none := by
  induction fuel generalizing c out left result with
  | zero => contradiction
  | succ fuel ih =>
    simp [runBlocks, Option.bind_eq_some_iff, guard] at ok
    obtain ⟨b, read, done, made, rendered, tail⟩ := ok
    let room := min window left - b.literals.size
    have complete : (sequences window out.size (b.literals.size-0) room b.steps b.steps.length).complete := by
      unfold block at done
      split at done
      · contradiction
      exact done
    obtain ⟨good, rerun, valid⟩ := render_again rendered complete slot
    have renderEq : render executable.copy (some slot) b.literals out 0 b.steps =
        (if good then some made else none) := rerun
    rw [runBlocks]
    simp only [Option.isSome_some, read, bind, Option.bind_some, guard, done, if_true, pure, renderEq]
    split at tail
    · rename_i last
      simp [Option.bind_eq_some_iff] at tail
      obtain ⟨final, rfl⟩ := tail
      have checks : (locateBlocks out.size [b.trace]).all (accepts slot) = good := by
        simpa [locateBlocks, Decoded.trace] using valid (fun next => locateBlocks next [])
      cases good <;> simp [last, final, checks]
    · rename_i more
      simp [Option.bind_eq_some_iff] at tail
      obtain ⟨rest, success, rfl⟩ := tail
      have checks : (locateBlocks out.size (b.trace :: rest.trace)).all (accepts slot) =
          (good && (locateBlocks made.size rest.trace).all (accepts slot)) :=
        valid (fun next => locateBlocks next rest.trace)
      cases good <;> simp [more, checks, ih success]
      split <;> rfl

/-- The last match lifetime per page suffices to recheck every match.
Conversely even one collision during such a lifetime makes at least
one recorded source unavailable. -/
theorem matches_iff {item physical result}
    (ok : decodeWith wire item physical = some result) (tape : ByteArray) :
    let count := (result.output.size + 2047) / 2048
    (matchesOf result.trace).all (accepts (pageSlot wordRead tape)) ↔
      PageSchedule.Valid 64 count (lastUse result.trace) (unpackChoices wordRead tape count) := by
  dsimp only
  rw [PageRead.valid_unpacked, List.all_eq_true]
  simp only [accepts, checkBytes, List.all_eq_true, List.mem_range, available, live_iff]
  constructor
  · intro reads i _ p lo need collision
    have early : lastUse result.trace p ≤ i-1 := by
      refine (lastUse_le_iff ..).mpr ⟨by omega, ?_⟩
      intro m member j inMatch source
      have present := reads m member j inMatch
      rw [source] at present
      have before : ¬ i ≤ (m.start + j) / 2048 := fun late => present i lo late collision
      omega
    omega
  · intro safe m member j inMatch i lo hi
    have bound := (match_bounds ok member).2
    exact safe i (by omega) _ lo (Nat.le_trans hi (lastUse_covers member inMatch))

end RegScript.Zstd.Native
