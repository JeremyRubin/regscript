import RegScript.ZstdDecode
import RegScript.ZstdPages

/-! Interpret the last_use assignments in z16_plan. A single table
entry can be followed independently of all other source pages. The
model has one assignment per fragment and skips the local fast path,
while the specification quantifies over every matched byte. -/
namespace RegScript.Zstd.Native

open ZstdBounds (Block Sequence)
open ZstdMatch (pieceLength piece_bounds pagePieces)

/-- A sequence starts at pos and copies its match after its literals. -/
structure PlannedMatch where
  pos : Nat
  step : Sequence

def PlannedMatch.start (m : PlannedMatch) := m.pos + m.step.literals

def locate (pos left : Nat) (after : Nat → List PlannedMatch) :
    List Sequence → List PlannedMatch
  | [] => after (pos + left)
  | s :: ss => ⟨pos, s⟩ :: locate (pos + s.literals + s.length) (left - s.literals) after ss

def locateBlocks (pos : Nat) : List Block → List PlannedMatch
  | [] => []
  | b :: bs => locate pos b.literals (fun next => locateBlocks next bs) b.steps

def matchesOf (trace : List Block) := locateBlocks 0 trace

private def ordered (lo : Nat) : List PlannedMatch → Prop
  | [] => True
  | m :: ms => lo ≤ m.start ∧ ordered (m.start + m.step.length) ms

private theorem ordered_blocks (pos : Nat) (bs : List Block) : ordered pos (locateBlocks pos bs) := by
  induction bs generalizing pos with
  | nil => trivial
  | cons b bs ih =>
    rw [locateBlocks]
    generalize b.literals = left
    induction b.steps generalizing pos left with
    | nil =>
      rw [locate]
      have h := ih (pos + left)
      cases eq : locateBlocks (pos + left) bs with
      | nil => trivial
      | cons m ms =>
        rw [eq, ordered] at h
        exact ⟨by omega, h.2⟩
    | cons s rest tail =>
      exact ⟨Nat.le_add_right .., tail (pos + s.literals + s.length) (left - s.literals)⟩

/-- The imperative store overwrites the previous value, without a max. -/
def stores (src prev p d n : Nat) : Nat :=
  if _more : 0 < n then
    let value := if (p-d) / 2048 = src then p / 2048 else prev
    let k := pieceLength p d n
    stores src value (p+k) d (n-k)
  else prev
termination_by n
decreasing_by
  have := (piece_bounds (p := p) (d := d) _more).1
  omega

private def covers (src hi p d n : Nat) :=
  ∀ j < n, (p + j - d) / 2048 = src → (p + j) / 2048 ≤ hi

private theorem stores_spec (src prev p d n : Nat)
    (monotone : src ≤ prev ∧ prev ≤ max src (p / 2048)) :
    (src ≤ stores src prev p d n ∧ stores src prev p d n ≤ max src ((p+n) / 2048)) ∧
    ∀ hi, stores src prev p d n ≤ hi ↔ prev ≤ hi ∧ covers src hi p d n := by
  induction n using Nat.strongRecOn generalizing prev p with
  | ind n ih =>
    rw [stores]
    split
    · rename_i more
      have ⟨pos, len, dst, source⟩ := piece_bounds (p := p) (d := d) more
      let k := pieceLength p d n
      let value := if (p-d) / 2048 = src then p / 2048 else prev
      have next : src ≤ value ∧ value ≤ max src ((p+k) / 2048) := by unfold value; split <;> omega
      have step := ih (n-k) (by unfold k; omega) value (p+k) next
      rw [show p+k+(n-k) = p+n by unfold k; omega] at step
      refine ⟨step.1, fun hi => (step.2 hi).trans ?_⟩
      constructor
      · rintro ⟨first, rest⟩
        refine ⟨by unfold value at first; split at first <;> omega, ?_⟩
        intro j small same
        by_cases here : j < k
        · unfold k at here
          unfold value at first
          split at first <;> omega
        · simpa only [show p+k+(j-k) = p+j by omega] using
            rest (j-k) (by unfold k at *; omega) (by rw [show p+k+(j-k) = p+j by omega]; exact same)
      · rintro ⟨old, all⟩
        refine ⟨?_, ?_⟩
        · unfold value
          split
          · exact all 0 more (by simpa)
          · exact old
        · intro j small same
          rw [Nat.add_assoc] at same ⊢
          exact all (k+j) (by unfold k at *; omega) same
    · rename_i h
      simpa [covers, show n = 0 by omega] using monotone

/-- Effect on a single planner entry. A page-local sequence skips
    the writes made by the cross-page match loop. -/
def record (src prev : Nat) (m : PlannedMatch) :=
  let here := m.pos % 2048
  if here ≠ 0 ∧ here + m.step.literals + m.step.length ≤ 2048 ∧
      m.step.distance ≤ here + m.step.literals then prev
  else stores src prev m.start m.step.distance m.step.length

/-- A sequence inside the current page only reads that page, whose
initial last use already covers these reads. -/
private theorem record_spec (src prev : Nat) (m : PlannedMatch)
    (monotone : src ≤ prev ∧ prev ≤ max src (m.start / 2048)) :
    (src ≤ record src prev m ∧ record src prev m ≤ max src ((m.start + m.step.length) / 2048)) ∧
    ∀ hi, record src prev m ≤ hi ↔
      prev ≤ hi ∧ covers src hi m.start m.step.distance m.step.length := by
  simp only [record]
  split
  · refine ⟨⟨monotone.1, by omega⟩, fun hi => ⟨?_, And.left⟩⟩
    intro h
    refine ⟨h, ?_⟩
    intro j hj same
    unfold PlannedMatch.start at *
    omega
  · exact stores_spec _ _ _ _ _ monotone

private theorem trace_spec (src prev pos : Nat) (ms : List PlannedMatch)
    (sorted : ordered pos ms) (bound : src ≤ prev ∧ prev ≤ max src (pos / 2048)) (hi : Nat) :
    ms.foldl (record src) prev ≤ hi ↔
      prev ≤ hi ∧ ∀ m ∈ ms, covers src hi m.start m.step.distance m.step.length := by
  induction ms generalizing prev pos with
  | nil => simp
  | cons m ms ih =>
    rw [ordered] at sorted
    have one := record_spec src prev m (by omega)
    rw [List.foldl_cons, ih _ _ sorted.2 one.1, one.2 hi]
    simp [and_assoc]

def lastUse (trace : List Block) (src : Nat) :=
  (matchesOf trace).foldl (record src) src

/-- A page's stored value is the least bound on its own arrival and
every destination page that reads a byte from it. -/
theorem lastUse_le_iff (trace : List Block) (src hi : Nat) :
    lastUse trace src ≤ hi ↔ src ≤ hi ∧ ∀ m ∈ matchesOf trace, ∀ j < m.step.length,
      (m.start + j - m.step.distance) / 2048 = src → (m.start + j) / 2048 ≤ hi :=
  trace_spec src src 0 (matchesOf trace) (ordered_blocks ..) (by omega) hi

theorem lastUse_covers {trace m} (atMatch : m ∈ matchesOf trace) {j : Nat}
    (within : j < m.step.length) :
    (m.start + j) / 2048 ≤ lastUse trace ((m.start + j - m.step.distance) / 2048) :=
  ((lastUse_le_iff ..).mp (Nat.le_refl _)).2 m atMatch j within rfl

/-- A placement accounting for the recorded match lifetimes (possibly
extended by VM reads) passes every owner check of that match. -/
theorem check_match {trace count last read tape m}
    (valid : PageSchedule.Valid 64 count last (unpackChoices read tape count))
    (retained : ∀ src < count, lastUse trace src ≤ last src)
    (atMatch : m ∈ matchesOf trace) (backed : m.step.distance ≤ m.start)
    (fits : m.start + m.step.length ≤ count * 2048) :
    checkPieces (pageSlot read tape) m.start m.step.distance
      (pagePieces m.start m.step.distance m.step.length) := by
  apply match_of_valid valid backed
  intro j hj
  exact ⟨by omega, Nat.le_trans (lastUse_covers atMatch hj) (retained _ (by omega))⟩

private def inBounds (endPos : Nat) (m : PlannedMatch) :=
  m.step.distance ≤ m.start ∧ m.start + m.step.length ≤ endPos

private theorem locate_bound (endPos window pos left room : Nat) (steps : List Sequence)
    (after : Nat → List PlannedMatch)
    (ok : (ZstdBounds.sequences window pos left room steps steps.length).complete)
    (fits : pos + left + room ≤ endPos)
    (tail : ∀ m ∈ after (pos +
      (ZstdBounds.sequences window pos left room steps steps.length).written), inBounds endPos m) :
    ∀ m ∈ locate pos left after steps, inBounds endPos m := by
  induction steps generalizing pos left room with
  | nil => exact tail
  | cons s ss ih =>
    simp only [List.length_cons, ZstdBounds.sequences] at ok tail
    split at ok
    · contradiction
    rename_i litOk
    rw [if_neg litOk] at tail
    split at ok
    · contradiction
    rename_i distOk
    rw [if_neg distOk] at tail
    simp only [locate, List.mem_cons, forall_eq_or_imp]
    refine ⟨by simp only [inBounds, PlannedMatch.start]; omega, ?_⟩
    rw [Nat.add_assoc pos s.literals]
    apply ih _ _ _ ok (by omega)
    simpa only [Nat.add_assoc] using tail

private theorem run_bound {pages window input c out left fuel result}
    (ok : runBlocks executable pages window input c out left fuel = some result) :
    ∀ m ∈ locateBlocks out.size result.trace, inBounds (out.size + left) m := by
  induction fuel generalizing c out left result with
  | zero => simp [runBlocks] at ok
  | succ fuel ih =>
    simp [runBlocks, Option.bind_eq_some_iff, guard] at ok
    obtain ⟨b, _, done, made, renderOk, tail⟩ := ok
    let limit := min window left
    have len := block_size renderOk window limit done
    have cap := (ZstdBounds.block_bound window out.size limit b.trace).2.1
    unfold ZstdBounds.block at done len cap
    split at done
    · contradiction
    rename_i bounds
    rw [if_neg bounds] at len cap
    have fits : out.size + b.literals.size + (limit - b.literals.size) ≤ out.size + left := by
      unfold limit
      simp only [Decoded.trace] at bounds
      omega
    split at tail
    · simp [Option.bind_eq_some_iff] at tail
      obtain ⟨_, rfl⟩ := tail
      rw [locateBlocks]
      apply locate_bound _ window _ _ _ _ _ done fits
      simp [locateBlocks]
    · simp [Option.bind_eq_some_iff] at tail
      obtain ⟨rest, success, rfl⟩ := tail
      have remaining := ih success
      rw [locateBlocks]
      apply locate_bound _ window _ _ _ _ _ done fits
      unfold ZstdBounds.block at remaining
      rw [if_neg bounds, len] at remaining
      dsimp only [Decoded.trace] at remaining cap ⊢
      unfold limit at remaining cap
      generalize (ZstdBounds.sequences _ _ _ _ _ _).written = n at remaining cap ⊢
      simpa only [show out.size + n + (left - n) = out.size + left by omega] using remaining

/-- Every recorded match in an accepted item has a backed source and
fits in the output, including the last short page. -/
theorem match_bounds {item physical result}
    (ok : decodeWith wire item physical = some result) {m} (atMatch : m ∈ matchesOf result.trace) :
    m.step.distance ≤ m.start ∧ m.start + m.step.length ≤ result.output.size := by
  rw [← executable_eq] at ok
  unfold decodeWith at ok
  split at ok <;> try contradiction
  simp only [bind, Option.bind_eq_some_iff] at ok
  obtain ⟨h, admitted, parsed⟩ := ok
  rw [(payload_complete admitted parsed).1]
  simpa only [Array.size_empty, Nat.zero_add, inBounds] using run_bound parsed m atMatch

/-- Thus no page index written into the uint16_t table can wrap. -/
theorem lastUse_bound {item physical result}
    (ok : decodeWith wire item physical = some result)
    {src} (present : src * 2048 < result.output.size) :
    lastUse result.trace src < (result.output.size + 2047) / 2048 ∧
    lastUse result.trace src < 2^16 := by
  have cap := (decode_bounds (by rw [executable_eq]; exact ok :
    decodeWith executable item physical = some result)).2.1
  suffices h : lastUse result.trace src ≤ (result.output.size - 1) / 2048 from by omega
  apply (lastUse_le_iff ..).mpr
  refine ⟨by omega, ?_⟩
  intro m atMatch j bound _
  have := (match_bounds ok atMatch).2
  omega

-- A match crosses both page boundaries at different offsets. The
-- trailing literals take the next block to byte 4096, where page zero
-- is used again. No later page requires page one.
#guard let trace : List Block :=
    [⟨4091, 1, [⟨2047, 5, 2⟩]⟩, ⟨0, 1, [⟨0, 4, 4096⟩]⟩]
  lastUse trace 0 == 2 && lastUse trace 1 == 1

end RegScript.Zstd.Native
