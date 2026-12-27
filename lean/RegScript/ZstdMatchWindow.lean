import RegScript.ZstdPlan

/-! Compression history in the P2 decoder. The distance guard is in
bytes. Each source page survives through at most eight later arrivals,
even for a match that overlaps its own output. Execution reads can
extend these lifetimes separately. -/
namespace RegScript.Zstd.Native

open ZstdBounds (Block Sequence sequences)

private theorem locate_window {window pos left room : Nat} {steps : List Sequence}
    (ok : (sequences window pos left room steps steps.length).complete)
    {after : Nat → List PlannedMatch}
    (tail : ∀ next, ∀ m ∈ after next, m.step.distance ≤ window) (start : Nat) :
    ∀ m ∈ locate start left after steps, m.step.distance ≤ window := by
  induction steps generalizing pos left room start with
  | nil => exact tail _
  | cons s ss ih =>
    simp only [List.length_cons, sequences] at ok
    split at ok
    · contradiction
    split at ok
    · contradiction
    simp only [locate, List.mem_cons, forall_eq_or_imp]
    exact ⟨by omega, ih ok _⟩

/-- The decoder builds each block's count from the steps actually
returned by the entropy reader, so completion checks every distance. -/
private theorem run_window {readers pages window input c out left fuel result}
    (ok : runBlocks readers pages window input c out left fuel = some result) (start : Nat) :
    ∀ m ∈ locateBlocks start result.trace, m.step.distance ≤ window := by
  induction fuel generalizing c out left result start with
  | zero => simp [runBlocks] at ok
  | succ fuel ih =>
    simp [runBlocks, Option.bind_eq_some_iff, guard] at ok
    obtain ⟨b, _, done, made, _, tail⟩ := ok
    unfold ZstdBounds.block at done
    split at done
    · contradiction
    split at tail
    · simp [Option.bind_eq_some_iff] at tail
      obtain ⟨_, rfl⟩ := tail
      rw [locateBlocks]
      exact locate_window done (by simp [locateBlocks]) start
    · simp [Option.bind_eq_some_iff] at tail
      obtain ⟨rest, success, rfl⟩ := tail
      rw [locateBlocks]
      exact locate_window done (ih success) start

variable {item : ByteArray} {physical : Nat} {result : Result}

/-- The admitted output size selects the 16 KiB window for every P2
block, including a short final block. -/
theorem match_window (ok : decodeWith wire item physical = some result)
    (large : 131072 < result.output.size) {m} (atMatch : m ∈ matchesOf result.trace) :
    m.step.distance ≤ 16384 := by
  rw [← executable_eq] at ok
  unfold decodeWith at ok
  split at ok <;> try contradiction
  obtain ⟨h, admitted, parsed⟩ := Option.bind_eq_some_iff.mp ok
  rw [(payload_complete admitted parsed).1] at large
  rw [payload, if_neg (Nat.not_le_of_gt large)] at parsed
  exact run_window parsed 0 m atMatch

/-- Apply a tighter distance bound to a particular stream, for example
three pages when every resolved distance is at most 6144 bytes. -/
theorem lastUse_of_distance {trace : List Block} {pages : Nat}
    (bound : ∀ m ∈ matchesOf trace, m.step.distance ≤ pages * 2048) (p : Nat) :
    lastUse trace p ≤ p + pages := by
  refine (lastUse_le_iff ..).mpr ⟨Nat.le_add_right .., ?_⟩
  intro m member j _ source
  have := bound m member
  omega

theorem lastUse_p2 (ok : decodeWith wire item physical = some result)
    (large : 131072 < result.output.size) (p : Nat) :
    lastUse result.trace p ≤ p + 8 :=
  lastUse_of_distance (fun _ member => match_window ok large member) p

/-- Matches that copy each byte within its page require no earlier
page to remain live. Even a one-byte distance can violate this at a
page boundary, so the hypothesis compares page numbers directly. -/
theorem lastUse_local {trace : List Block}
    (localCopy : ∀ m ∈ matchesOf trace, ∀ j < m.step.length,
      (m.start + j - m.step.distance) / 2048 = (m.start + j) / 2048) (p : Nat) :
    lastUse trace p = p := by
  apply Nat.le_antisymm
  · refine (lastUse_le_iff ..).mpr ⟨Nat.le_refl _, ?_⟩
    intro m member j within source
    exact Nat.le_of_eq ((localCopy m member j within).symm.trans source)
  exact ((lastUse_le_iff ..).mp (Nat.le_refl _)).1

-- At the sequence accounting layer, eight full literal blocks and a
-- three-byte match at distance 16384 require page 56 through page 64.
example :
    let trace : List Block := List.replicate 8 ⟨16384, 0, []⟩ ++ [⟨0, 1, [⟨0, 3, 16384⟩]⟩]
    (ZstdBounds.decode 131075 trace).complete ∧ lastUse trace 56 = 64 := by
  intro trace
  refine ⟨by decide, Nat.le_antisymm ?_ ?_⟩
  · apply lastUse_of_distance (pages := 8)
    simp [trace, matchesOf, locateBlocks, locate, List.replicate_succ]
  · have member : (⟨131072, ⟨0, 3, 16384⟩⟩ : PlannedMatch) ∈ matchesOf trace := by
      simp [trace, matchesOf, locateBlocks, locate, List.replicate_succ]
    exact lastUse_covers member (j := 0) (by decide)

end RegScript.Zstd.Native
