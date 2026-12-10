import RegScript.LookbackMeter

namespace RegScript.CSource.Lookback

open LZ4Block (Bytes)

structure ReadMeter where
  resident : Option Nat
  work : Nat
  deriving DecidableEq

def runMeter (tariff : Nat → Option FrameTariff) (events : List MeterEvent)
    (state : ReadMeter) : Option ReadMeter :=
  (meter tariff events state.resident state.work).map fun (resident, work) => ⟨resident, work⟩

theorem runMeter_append (tariff : Nat → Option FrameTariff) (before after : List MeterEvent)
    (state : ReadMeter) :
    runMeter tariff (before ++ after) state =
      (runMeter tariff before state >>= runMeter tariff after) := by
  unfold runMeter
  rw [meter_append]
  cases meter tariff before state.resident state.work <;> rfl

def loadFrame (tariff : Nat → Option FrameTariff) (index : Nat) (state : ReadMeter) :
    Option ReadMeter :=
  runMeter tariff [.frame index] state

/-- Requests made by the C through loop, in increasing index order. -/
def frameEvents (cursor : Nat) : Nat → List MeterEvent
  | 0 => []
  | n + 1 => .frame cursor :: frameEvents (cursor + 1) n

private theorem through_run_meter (tariff : Nat → Option FrameTariff) (count cursor : Nat)
    (state : ReadMeter) :
    through.run (loadFrame tariff) cursor count state =
      runMeter tariff (frameEvents cursor count) state := by
  induction count generalizing cursor state with
  | zero => rfl
  | succ count ih =>
    change (loadFrame tariff cursor state >>= through.run (loadFrame tariff) (cursor + 1) count) =
      runMeter tariff ([.frame cursor] ++ frameEvents (cursor + 1) count) state
    rw [runMeter_append]
    change (loadFrame tariff cursor state >>= through.run (loadFrame tariff) (cursor + 1) count) =
      (loadFrame tariff cursor state >>= runMeter tariff (frameEvents (cursor + 1) count))
    cases run : loadFrame tariff cursor state with
    | none => rfl
    | some next => exact ih (cursor + 1) next

theorem through_meter (tariff : Nat → Option FrameTariff) (cursor endPos : Nat) (state : ReadMeter) :
    through (loadFrame tariff) endPos cursor state =
      runMeter tariff (frameEvents cursor (endPos - cursor)) state :=
  through_run_meter tariff _ _ state

def prepareFrame (tariff : Nat → Option FrameTariff) (preflight : Bool)
    (cursor index : Nat) (state : ReadMeter) : Option ReadMeter := do
  let ready ← if preflight then through (loadFrame tariff) (index + 1) cursor state else some state
  loadFrame tariff index ready

def preparationEvents (preflight : Bool) (cursor index : Nat) : List MeterEvent :=
  (if preflight then frameEvents cursor (index + 1 - cursor) else []) ++ [.frame index]

def advanceCursor (preflight : Bool) (cursor index : Nat) : Nat :=
  if preflight then max cursor (index + 1) else cursor

theorem prepare_meter (tariff : Nat → Option FrameTariff) (preflight : Bool)
    (cursor index : Nat) (state : ReadMeter) :
    prepareFrame tariff preflight cursor index state =
      runMeter tariff (preparationEvents preflight cursor index) state := by
  cases preflight
  · rfl
  · simp only [prepareFrame, if_true, preparationEvents]
    rw [through_meter, runMeter_append]
    rfl

/-- C read control flow over logical frame contents and the certified
loader's projected resident and work. The cursor counts frames already
visited in the current structural or layout pass. -/
def readMetered (tariff : Nat → Option FrameTariff) (program : Bytes)
    (width pos length : Nat) (preflight : Bool) (cursor : Nat) (state : ReadMeter) :
    Option (Bytes × Nat × ReadMeter) := do
  if program.length < pos ∨ program.length - pos < length then none
  else if length = 0 then some ([], cursor, state)
  else
    let index := pos / width
    let first ← prepareFrame tariff preflight cursor index state
    let cursor' := advanceCursor preflight cursor index
    let bytes := (frameView program width index).drop (pos % width)
    if length ≤ bytes.length then some (bytes.take length, cursor', first)
    else if 520 < length then none
    else
      let next ← prepareFrame tariff preflight cursor' (index + 1) first
      let tail := frameView program width (index + 1)
      if tail.length < length - bytes.length then none
      else some (bytes ++ tail.take (length - bytes.length),
        advanceCursor preflight cursor' (index + 1), next)

def readEvents (program : Bytes) (width pos length : Nat) (preflight : Bool) (cursor : Nat) :
    List MeterEvent × Nat :=
  let index := pos / width
  let afterFirst := advanceCursor preflight cursor index
  if length = 0 then ([], cursor)
  else
    let first := preparationEvents preflight cursor index
    if length ≤ ((frameView program width index).drop (pos % width)).length then
      (first, afterFirst)
    else (first ++ preparationEvents preflight afterFirst (index + 1),
      advanceCursor preflight afterFirst (index + 1))

private theorem twoFrames_fit (program : Bytes) (width pos length : Nat)
    (minimum : 520 ≤ width) (operand : length ≤ 520) (fits : pos + length ≤ program.length) :
    length - ((frameView program width (pos / width)).drop (pos % width)).length ≤
      (frameView program width (pos / width + 1)).length := by
  have base := Nat.div_add_mod pos width
  have off := Nat.mod_lt pos (by omega : 0 < width)
  simp only [frameView, List.length_drop, List.length_take, Nat.mul_add, Nat.mul_one]
  omega

/-- A legal read emits the stated frame requests, including through-loads
before operand reads, and returns the exact contiguous bytes on success.
The theorem covers lack of work via the failure of the same event trace. -/
theorem read_meter_trace (tariff : Nat → Option FrameTariff) (program : Bytes)
    (width pos length : Nat) (preflight : Bool) (cursor : Nat) (state : ReadMeter)
    (minimum : 520 ≤ width) (operand : length ≤ 520) (fits : pos + length ≤ program.length) :
    readMetered tariff program width pos length preflight cursor state =
      (runMeter tariff (readEvents program width pos length preflight cursor).1 state).map
        fun t => ((program.drop pos).take length,
          (readEvents program width pos length preflight cursor).2, t) := by
  have inRange : ¬(program.length < pos ∨ program.length - pos < length) := by omega
  have withinScratch : ¬520 < length := by omega
  have second : ¬(frameView program width (pos / width + 1)).length <
      length - ((frameView program width (pos / width)).drop (pos % width)).length :=
    Nat.not_lt.mpr (twoFrames_fit program width pos length minimum operand fits)
  have view := readView_eq program width pos length minimum operand fits
  by_cases empty : length = 0
  · subst length
    have position : pos ≤ program.length := by omega
    cases state
    simp [readMetered, readEvents, position, runMeter, meter]
  · by_cases single : length ≤ ((frameView program width (pos / width)).drop (pos % width)).length
    · simp only [readMetered, readEvents, inRange, empty, if_false, prepare_meter, if_pos single]
      simp only [readView, if_pos single] at view
      cases runMeter tariff (preparationEvents preflight cursor (pos / width)) state <;>
        simp [Option.bind, view]
    · simp only [readMetered, readEvents, inRange, empty, if_false, prepare_meter,
        withinScratch, if_neg single, runMeter_append]
      simp only [readView, if_neg single] at view
      cases runMeter tariff (preparationEvents preflight cursor (pos / width)) state with
      | none => rfl
      | some first =>
        simp only [Bind.bind, Option.bind, second, if_false, view]
        cases runMeter tariff
          (preparationEvents preflight (advanceCursor preflight cursor (pos / width))
            (pos / width + 1)) first <;> rfl

/-- Fixed-size operand reads are performed in source order. The size
list describes actual reads, with skipped bytes handled by the caller's
cursor rather than emitted as frame requests. -/
def readSeries (tariff : Nat → Option FrameTariff) (program : Bytes) (width : Nat)
    (preflight : Bool) : List Nat → Nat → Nat → ReadMeter → Option (List Bytes × Nat × ReadMeter)
  | [], _, cursor, state => some ([], cursor, state)
  | count :: rest, pos, cursor, state => do
    let (bytes, seen, next) ← readMetered tariff program width pos count preflight cursor state
    let (tail, finalCursor, finalState) ← readSeries tariff program width preflight rest
      (pos + count) seen next
    pure (bytes :: tail, finalCursor, finalState)

def seriesEvents (program : Bytes) (width : Nat) (preflight : Bool) :
    List Nat → Nat → Nat → List MeterEvent × Nat
  | [], _, cursor => ([], cursor)
  | count :: rest, pos, cursor =>
    let first := readEvents program width pos count preflight cursor
    let tail := seriesEvents program width preflight rest (pos + count) first.2
    (first.1 ++ tail.1, tail.2)

def operandSlices (program : Bytes) : List Nat → Nat → List Bytes
  | [], _ => []
  | count :: rest, pos => (program.drop pos).take count :: operandSlices program rest (pos + count)

theorem series_meter_trace (tariff : Nat → Option FrameTariff) (program : Bytes)
    (width : Nat) (preflight : Bool) (counts : List Nat) (pos cursor : Nat) (state : ReadMeter)
    (minimum : 520 ≤ width) (operands : ∀ count ∈ counts, count ≤ 520)
    (fits : pos + counts.sum ≤ program.length) :
    readSeries tariff program width preflight counts pos cursor state =
      (runMeter tariff (seriesEvents program width preflight counts pos cursor).1 state).map
        fun t => (operandSlices program counts pos,
          (seriesEvents program width preflight counts pos cursor).2, t) := by
  induction counts generalizing pos cursor state with
  | nil => rfl
  | cons count rest ih =>
    have countBound := operands count (by simp)
    have restBound : ∀ n ∈ rest, n ≤ 520 := fun n h => operands n (List.mem_cons_of_mem count h)
    simp only [List.sum_cons] at fits
    have readBound : pos + count ≤ program.length := by omega
    have tailBound : pos + count + rest.sum ≤ program.length := by omega
    simp only [readSeries, seriesEvents, operandSlices, runMeter_append,
      read_meter_trace tariff program width pos count preflight cursor state minimum countBound readBound]
    cases runMeter tariff (readEvents program width pos count preflight cursor).1 state with
    | none => rfl
    | some first =>
      simp only [Option.map_some, Bind.bind, Option.bind]
      rw [ih _ _ _ restBound tailBound]
      cases runMeter tariff (seriesEvents program width preflight rest (pos + count)
        (readEvents program width pos count preflight cursor).2).1 first <;> rfl

theorem operand_readers_source :
    operandReaderSources = (r#"_Bool rs_take(Reader *r, size_t n, RsSpan *out) {
    if (n > r->bytes.len - r->pos)
        return 0;
    if (out && r->code) {
        if (!rs_code_read(r->code, r->pos, n, out))
            return 0;
    } else if (out) {
        *out = (RsSpan){r->bytes.data ? r->bytes.data + r->pos : ((void *)0), n};
    }
    r->pos += n;
    return 1;
}"#, r#"_Bool rs_byte(Reader *r, uint8_t *out) {
    if (r->pos == r->bytes.len)
        return 0;
    if (r->code) {
        RsSpan value;
        if (!rs_take(r, 1, &value))
            return 0;
        *out = value.data[0];
    } else {
        *out = r->bytes.data[r->pos++];
    }
    return 1;
}"#) := rfl

/-- The patched `rs_take` first enforces the current enclosing range.
A skip advances the program position without loading a frame. An actual
operand read delegates to the metered code source. -/
def takeMetered (tariff : Nat → Option FrameTariff) (program : Bytes)
    (width pos limit count : Nat) (operand preflight : Bool) (cursor : Nat) (state : ReadMeter) :
    Option (Bytes × Nat × Nat × ReadMeter) :=
  if limit - pos < count then none
  else if operand then
    (readMetered tariff program width pos count preflight cursor state).map
      fun (bytes, seen, next) => (bytes, pos + count, seen, next)
  else some ([], pos + count, cursor, state)

theorem skip_meter_trace (tariff : Nat → Option FrameTariff) (program : Bytes)
    (width pos limit count : Nat) (preflight : Bool) (cursor : Nat) (state : ReadMeter)
    (fits : pos + count ≤ limit) :
    takeMetered tariff program width pos limit count false preflight cursor state =
      some ([], pos + count, cursor, state) := by
  simp [takeMetered, show ¬limit - pos < count by omega]

theorem take_meter_trace (tariff : Nat → Option FrameTariff) (program : Bytes)
    (width pos limit count : Nat) (preflight : Bool) (cursor : Nat) (state : ReadMeter)
    (minimum : 520 ≤ width) (operand : count ≤ 520) (fits : pos + count ≤ limit)
    (inside : limit ≤ program.length) :
    takeMetered tariff program width pos limit count true preflight cursor state =
      (runMeter tariff (readEvents program width pos count preflight cursor).1 state).map
        fun t => ((program.drop pos).take count, pos + count,
          (readEvents program width pos count preflight cursor).2, t) := by
  simp only [takeMetered, show ¬limit - pos < count by omega, if_false, if_true]
  rw [read_meter_trace tariff program width pos count preflight cursor state minimum operand (by omega),
    Option.map_map]
  rfl

end RegScript.CSource.Lookback
