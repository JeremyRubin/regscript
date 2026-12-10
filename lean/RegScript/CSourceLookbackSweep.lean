import RegScript.CSourceLookbackSchedule

namespace RegScript.CSource.Lookback

open LZ4Block (Bytes)

/-- During a forward scan, the last frame of a nonempty visited prefix
is still resident. The empty prefix can start with a resident from
execution, as in the signature-site layout scan. -/
def PrefixResident (cursor : Nat) (state : ReadMeter) : Prop :=
  0 < cursor → state.resident = some (cursor - 1)

theorem frameCount_has (length width index : Nat) (positive : 0 < width) :
    index < frameCount length width ↔ index * width < length := by
  unfold frameCount
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le positive, Nat.add_mul, Nat.one_mul]
  omega

theorem frameCount_mono (width : Nat) {a b : Nat} (ordered : a ≤ b) :
    frameCount a width ≤ frameCount b width := by
  unfold frameCount
  exact Nat.div_le_div_right (by omega)

theorem load_resident (tariff : Nat → Option FrameTariff) (index : Nat)
    (state next : ReadMeter) (ok : loadFrame tariff index state = some next) :
    next.resident = some index := by
  by_cases hit : state.resident = some index
  · simpa [loadFrame, runMeter, meter, eventCost, hit, Option.bind] using
      congrArg (Option.map ReadMeter.resident) ok.symm
  · cases entry : tariff index with
    | none => simp [loadFrame, runMeter, meter, eventCost, hit, entry, Option.bind] at ok
    | some f =>
      simp only [loadFrame, runMeter, meter, eventCost, if_neg hit, entry,
        Option.map_some, Bind.bind, Option.bind] at ok
      split at ok
      · cases ok
        rfl
      · contradiction

theorem load_hit (tariff : Nat → Option FrameTariff) (index : Nat)
    (state : ReadMeter) (hit : state.resident = some index) :
    loadFrame tariff index state = some state := by
  rcases state with ⟨resident, work⟩
  change resident = some index at hit
  simp [loadFrame, runMeter, meter, eventCost, hit, Option.bind]

private theorem through_run_resident {tariff : Nat → Option FrameTariff}
    {cursor count : Nat} (state next : ReadMeter) (prefixState : PrefixResident cursor state)
    (ok : through.run (loadFrame tariff) cursor count state = some next) :
    PrefixResident (cursor + count) next := by
  induction count generalizing cursor state with
  | zero =>
    cases ok
    exact prefixState
  | succ count ih =>
    simp only [through.run] at ok
    cases loaded : loadFrame tariff cursor state with
    | none => simp [loaded, Option.bind] at ok
    | some loadedState =>
      have prefixNext : PrefixResident (cursor + 1) loadedState := by
        intro _
        simpa using load_resident tariff cursor state loadedState loaded
      have later : through.run (loadFrame tariff) (cursor + 1) count loadedState = some next := by
        simpa [loaded, Option.bind] using ok
      simpa only [show cursor + 1 + count = cursor + (count + 1) by omega] using
        ih loadedState prefixNext later

theorem through_resident {tariff : Nat → Option FrameTariff} {cursor endPos : Nat}
    {state next : ReadMeter} (prefixState : PrefixResident cursor state) (ordered : cursor ≤ endPos)
    (ok : through (loadFrame tariff) endPos cursor state = some next) :
    PrefixResident endPos next := by
  have finished := through_run_resident state next prefixState ok
  rwa [show cursor + (endPos - cursor) = endPos by omega] at finished

/-- A forward request through the read's own frame ends in a cache hit.
Only the frames newly visited by the through loop incur load charges. -/
theorem prepare_forward (tariff : Nat → Option FrameTariff) (cursor index : Nat)
    (state : ReadMeter) (prefixState : PrefixResident cursor state) (ordered : cursor ≤ index + 1) :
    prepareFrame tariff true cursor index state =
      through (loadFrame tariff) (index + 1) cursor state := by
  simp only [prepareFrame, if_true]
  cases loaded : through (loadFrame tariff) (index + 1) cursor state with
  | none => rfl
  | some next =>
    have hit := through_resident prefixState ordered loaded (Nat.zero_lt_succ index)
    exact load_hit tariff index next (by simpa using hit)

theorem read_frames {program : Bytes} {width pos length : Nat}
    (minimum : 520 ≤ width) (nonempty : 0 < length) (operand : length ≤ 520)
    (fits : pos + length ≤ program.length) :
    let index := pos / width
    let tail := (frameView program width index).drop (pos % width)
    frameCount (pos + length) width = if length ≤ tail.length then index + 1 else index + 2 := by
  let index := pos / width
  let off := pos % width
  let tail := (frameView program width index).drop off
  have widthPos : 0 < width := by omega
  have div := Nat.div_add_mod pos width
  change width * index + off = pos at div
  have offLt := Nat.mod_lt pos widthPos
  change off < width at offLt
  have room : off + length ≤ program.length - width * index := by omega
  have lengthTail : tail.length = min width (program.length - width * index) - off := by
    simp [tail, frameView]
  have ordered : index < frameCount (pos + length) width := by
    rw [frameCount_has _ _ _ widthPos, Nat.mul_comm]
    omega
  change frameCount (pos + length) width = if length ≤ tail.length then index + 1 else index + 2
  by_cases single : length ≤ tail.length
  · rw [if_pos single]
    have endAt : ¬index + 1 < frameCount (pos + length) width := by
      rw [frameCount_has _ _ _ widthPos, Nat.add_mul, Nat.one_mul, Nat.mul_comm index]
      rw [lengthTail] at single
      omega
    omega
  · rw [if_neg single]
    have crosses : index + 1 < frameCount (pos + length) width := by
      rw [frameCount_has _ _ _ widthPos, Nat.add_mul, Nat.one_mul, Nat.mul_comm index]
      rw [lengthTail] at single
      omega
    have endAt : ¬index + 2 < frameCount (pos + length) width := by
      rw [frameCount_has _ _ _ widthPos, Nat.add_mul, Nat.mul_comm index, Nat.two_mul]
      omega
    omega

def sweptCursor (width pos length cursor : Nat) : Nat :=
  if length = 0 then cursor else frameCount (pos + length) width

/-- Under the forward-scan invariant, the exact metered operand read has
the effect of sweeping just the new part of the frame prefix. This covers
zero-byte reads, resident hits and operands that cross into a short frame. -/
theorem read_preflight_sweep (tariff : Nat → Option FrameTariff) (program : Bytes)
    (width pos length cursor : Nat) (state : ReadMeter)
    (minimum : 520 ≤ width) (operand : length ≤ 520) (fits : pos + length ≤ program.length)
    (frontier : cursor ≤ frameCount pos width) (prefixState : PrefixResident cursor state) :
    readMetered tariff program width pos length true cursor state =
      (through (loadFrame tariff) (sweptCursor width pos length cursor) cursor state).map
        fun next => ((program.drop pos).take length, sweptCursor width pos length cursor, next) := by
  have widthPos : 0 < width := by omega
  have ahead : cursor ≤ pos / width + 1 := by
    have cover : ¬pos / width + 1 < frameCount pos width := by
      rw [frameCount_has _ _ _ widthPos, Nat.add_mul, Nat.one_mul, Nat.mul_comm (pos / width)]
      have div := Nat.div_add_mod pos width
      have off := Nat.mod_lt pos widthPos
      omega
    omega
  rw [read_meter_trace tariff program width pos length true cursor state minimum operand fits]
  by_cases empty : length = 0
  · simp [readEvents, sweptCursor, empty, runMeter, meter, through, through.run]
  · have count := read_frames (program := program) minimum (by omega) operand fits
    dsimp only at count
    by_cases single : length ≤ ((frameView program width (pos / width)).drop (pos % width)).length
    · simp only [sweptCursor, empty, if_false, if_pos single] at count ⊢
      simp only [readEvents, empty, if_false, if_pos single, advanceCursor, if_true,
        Nat.max_eq_right ahead, count]
      rw [← prepare_meter, prepare_forward tariff cursor _ state prefixState ahead]
    · simp only [sweptCursor, empty, if_false, if_neg single] at count ⊢
      simp only [readEvents, empty, if_false, if_neg single, advanceCursor, if_true,
        Nat.max_eq_right ahead, Nat.max_eq_right (show pos / width + 1 ≤ pos / width + 1 + 1 by omega),
        count, runMeter_append, ← prepare_meter]
      rw [show pos / width + 2 = pos / width + 1 + 1 by omega,
        through_append (loadFrame tariff) cursor (pos / width + 1) (pos / width + 1 + 1)
          state ahead (by omega), prepare_forward tariff cursor _ state prefixState ahead]
      cases got : through (loadFrame tariff) (pos / width + 1) cursor state with
      | none => rfl
      | some next =>
        have resident := through_resident prefixState ahead got
        have nextSweep : runMeter tariff
            (preparationEvents true (pos / width + 1) (pos / width + 1)) next =
          through (loadFrame tariff) (pos / width + 1 + 1) (pos / width + 1) next :=
          (prepare_meter tariff true _ _ next).symm.trans
            (prepare_forward tariff _ _ _ resident (by omega))
        simp only [Bind.bind, Option.bind_some, nextSweep]

/-- The returned frame cursor is bounded by the consumed byte prefix.
Together with through_resident this reestablishes the forward invariant
for the next read, including after skipping an operand or unwinding IF. -/
theorem sweptCursor_bounds (width pos length cursor : Nat)
    (before : cursor ≤ frameCount pos width) :
    cursor ≤ sweptCursor width pos length cursor ∧
      sweptCursor width pos length cursor ≤ frameCount (pos + length) width := by
  have later := frameCount_mono width (Nat.le_add_right pos length)
  by_cases empty : length = 0
  · simp [sweptCursor, empty, before]
  · simp [sweptCursor, empty, Nat.le_trans before later]

end RegScript.CSource.Lookback
