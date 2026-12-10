import RegScript.CSourceLookbackSweep

namespace RegScript.CSource.Lookback

open LZ4Block (Bytes)

theorem frameCount_cursor (pos width : Nat) (positive : 0 < width) :
    pos / width ≤ frameCount pos width ∧ frameCount pos width ≤ pos / width + 1 := by
  constructor
  · exact Nat.div_le_div_right (by omega : pos ≤ pos + width - 1)
  · have nonempty : ¬pos / width + 1 < frameCount pos width := by
      rw [frameCount_has _ _ _ positive, Nat.add_mul, Nat.one_mul, Nat.mul_comm (pos / width)]
      have div := Nat.div_add_mod pos width
      have off := Nat.mod_lt pos positive
      omega
    omega

private theorem through_one (tariff : Nat → Option FrameTariff) (index : Nat) (state : ReadMeter) :
    through (loadFrame tariff) (index + 1) index state = loadFrame tariff index state := by
  simp only [through, Nat.add_sub_cancel_left, through.run]
  cases loadFrame tariff index state <;> rfl

private theorem through_nonempty_resident (tariff : Nat → Option FrameTariff) (start stop : Nat)
    (state next : ReadMeter) (positive : start < stop)
    (loaded : through (loadFrame tariff) stop start state = some next) :
    next.resident = some (stop - 1) := by
  rw [through_append (loadFrame tariff) start (start + 1) stop state (by omega) (by omega),
    through_one] at loaded
  cases first : loadFrame tariff start state with
  | none => simp [first, Option.bind] at loaded
  | some ready =>
    have hit := load_resident tariff start state ready first
    have prefixReady : PrefixResident (start + 1) ready := fun _ => by simpa using hit
    rw [first] at loaded
    exact through_resident prefixReady (by omega) loaded (by omega)

private theorem through_drop_hit (tariff : Nat → Option FrameTariff) (start stop : Nat)
    (positive : start < stop) (state : ReadMeter) (hit : state.resident = some start) :
    through (loadFrame tariff) stop start state =
      through (loadFrame tariff) stop (start + 1) state := by
  rw [through_append (loadFrame tariff) start (start + 1) stop state (by omega) (by omega),
    through_one, load_hit tariff _ state hit]
  rfl

theorem readEvents_execution_cursor (program : Bytes) (width pos length cursor : Nat) :
    (readEvents program width pos length false cursor).2 = cursor := by
  unfold readEvents
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- Outside preflight, an individual nonempty read loads the frames that
intersect the requested byte interval, in increasing order. Its first
load starts at that interval rather than sweeping skipped frames. -/
theorem read_execution_frames (tariff : Nat → Option FrameTariff) (program : Bytes)
    (width pos length cursor : Nat) (state : ReadMeter) (minimum : 520 ≤ width)
    (positive : 0 < length) (operand : length ≤ 520) (fits : pos + length ≤ program.length) :
    runMeter tariff (readEvents program width pos length false cursor).1 state =
      through (loadFrame tariff) (frameCount (pos + length) width) (pos / width) state := by
  have frames := read_frames (program := program) minimum positive operand fits
  dsimp only at frames
  rw [through_meter]
  simp only [readEvents, if_neg (Nat.ne_of_gt positive), preparationEvents, Bool.false_eq_true,
    if_false, List.nil_append, frames]
  split
  · rw [show pos / width + 1 - pos / width = 1 by omega]
    rfl
  · rw [show pos / width + 2 - pos / width = 2 by omega]
    rfl

/-- Splitting a contiguous execution operand interval into smaller reads
has the same metered effect. A shared boundary frame is already resident,
so a repeated request for that frame cannot add another decode charge. -/
theorem execution_series_frames (tariff : Nat → Option FrameTariff) (program : Bytes)
    (width pos cursor : Nat) (counts : List Nat) (state : ReadMeter) (minimum : 520 ≤ width)
    (operands : ∀ count ∈ counts, count ≤ 520) (fits : pos + counts.sum ≤ program.length) :
    runMeter tariff (seriesEvents program width false counts pos cursor).1 state =
      if counts.sum = 0 then some state else
        through (loadFrame tariff) (frameCount (pos + counts.sum) width) (pos / width) state := by
  induction counts generalizing pos state with
  | nil => rfl
  | cons count rest ih =>
    have countBound := operands count (by simp)
    have restBound : ∀ n ∈ rest, n ≤ 520 := fun n h => operands n (List.mem_cons_of_mem _ h)
    simp only [List.sum_cons] at fits
    have tailFits : (pos + count) + rest.sum ≤ program.length := by omega
    simp only [seriesEvents, readEvents_execution_cursor, runMeter_append, List.sum_cons]
    by_cases empty : count = 0
    · subst count
      rw [show (readEvents program width pos 0 false cursor).1 = [] by rfl]
      simpa only [runMeter, meter, Option.map_some, Bind.bind, Option.bind_some,
        Nat.zero_add, Nat.add_zero] using ih pos state restBound (by omega)
    · have nonempty : 0 < count := Nat.pos_of_ne_zero empty
      rw [read_execution_frames tariff program width pos count cursor state minimum nonempty
        countBound (by omega)]
      let start := pos / width
      let middle := frameCount (pos + count) width
      let next := (pos + count) / width
      let final := frameCount (pos + (count + rest.sum)) width
      change (through (loadFrame tariff) middle start state >>=
        runMeter tariff (seriesEvents program width false rest (pos + count) cursor).1) =
        if count + rest.sum = 0 then some state else through (loadFrame tariff) final start state
      rw [if_neg (by omega : count + rest.sum ≠ 0)]
      have widthPos : 0 < width := by omega
      have before : start < middle := by
        rw [frameCount_has _ _ _ widthPos]
        have h := Nat.div_mul_le_self pos width
        change start * width ≤ pos at h
        omega
      have after : middle ≤ final := frameCount_mono width (by omega)
      rw [through_append (loadFrame tariff) start middle final state (Nat.le_of_lt before) after]
      cases first : through (loadFrame tariff) middle start state with
      | none => rfl
      | some current =>
        simp only [Bind.bind, Option.bind_some]
        rw [ih _ current restBound tailFits]
        by_cases emptyTail : rest.sum = 0
        · have equal : final = middle := by simp [final, middle, emptyTail]
          simp [emptyTail, equal, through, through.run]
        · rw [if_neg emptyTail, Nat.add_assoc]
          change through (loadFrame tariff) final next current =
            through (loadFrame tariff) final middle current
          obtain ⟨lo, hi⟩ := frameCount_cursor (pos + count) width widthPos
          change next ≤ middle at lo
          change middle ≤ next + 1 at hi
          by_cases adjacent : next = middle
          · rw [adjacent]
          · have equal : middle = next + 1 := by omega
            have resident := through_nonempty_resident tariff start middle state current before first
            have hit : current.resident = some next := by simpa [equal] using resident
            rw [through_drop_hit tariff next final (by omega) current hit, equal]

end RegScript.CSource.Lookback
