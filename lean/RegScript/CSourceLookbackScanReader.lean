import RegScript.CSourceLookbackSweep

namespace RegScript.CSource.Lookback

open LZ4Block (Bytes)

/-- Operand-reading actions of the patched walker.
A skip changes the byte cursor. A take can use its bytes to select the
next action, for example when reading a CompactSize field. -/
inductive ScanRead (α : Type) where
  | done (value : α)
  | reject
  | skip (count : Nat) (next : ScanRead α)
  | take (count : Nat) (next : Bytes → ScanRead α)

def ScanRead.bind (next : α → ScanRead β) : ScanRead α → ScanRead β
  | .done value => next value
  | .reject => .reject
  | .skip count rest => .skip count (rest.bind next)
  | .take count rest => .take count fun bytes => (rest bytes).bind next

instance : Monad ScanRead where
  pure := .done
  bind read next := read.bind next

def ScanRead.All (property : α → Prop) : ScanRead α → Prop
  | .done value => property value
  | .reject => True
  | .skip _ next => next.All property
  | .take _ next => ∀ bytes, (next bytes).All property

theorem ScanRead.all_bind (read : ScanRead α) (next : α → ScanRead β)
    (property : β → Prop) (kept : ∀ value, (next value).All property) :
    (read.bind next).All property := by
  induction read with
  | done value => exact kept value
  | reject => trivial
  | skip count rest ih => exact ih
  | take count rest ih => exact ih

/-- Span sizes for materialized operands. Skips do not borrow from the
small spanning buffer and may cover an entire remaining range. -/
def ScanRead.Bounded (maxRead : Nat) : ScanRead α → Prop
  | .done _ | .reject => True
  | .skip _ next => next.Bounded maxRead
  | .take count next => count ≤ maxRead ∧ ∀ bytes, (next bytes).Bounded maxRead

theorem ScanRead.bounded_bind (read : ScanRead α) (next : α → ScanRead β) (maxRead : Nat)
    (initial : read.Bounded maxRead) (bounded : ∀ value, (next value).Bounded maxRead) :
    (read.bind next).Bounded maxRead := by
  induction read with
  | done value => exact bounded value
  | reject => trivial
  | skip _ _ ih => exact ih initial
  | take _ _ ih => exact ⟨initial.1, fun bytes => ih bytes (initial.2 bytes)⟩

structure ScanPosition where
  pos : Nat
  visited : Nat
  deriving DecidableEq

abbrev ScanRead.Result (α : Type) := α × ScanPosition

/-- Run a scan reader over a contiguous program, remembering through which
frame the materialized operands would have forced validation. -/
def ScanRead.flat (program : Bytes) (width limit : Nat) :
    ScanRead α → ScanPosition → Option (Result α)
  | .done value, pos => some (value, pos)
  | .reject, _ => none
  | .skip count rest, pos =>
    if count ≤ limit - pos.pos then flat program width limit rest {pos with pos := pos.pos + count}
    else none
  | .take count rest, pos =>
    if count ≤ limit - pos.pos ∧ count ≤ 520 then
      flat program width limit (rest ((program.drop pos.pos).take count))
        ⟨pos.pos + count, sweptCursor width pos.pos count pos.visited⟩
    else none

/-- The same reader actions through the framed source. The output span of a
materialized read is consumed before the script performs its next action. -/
def ScanRead.framed (tariff : Nat → Option FrameTariff) (program : Bytes) (width limit : Nat)
    (preflight : Bool) : ScanRead α → ScanPosition → ReadMeter → Option (α × ScanPosition × ReadMeter)
  | .done value, pos, state => some (value, pos, state)
  | .reject, _, _ => none
  | .skip count rest, pos, state =>
    if count ≤ limit - pos.pos then
      framed tariff program width limit preflight rest {pos with pos := pos.pos + count} state
    else none
  | .take count rest, pos, state => do
    if count ≤ limit - pos.pos ∧ count ≤ 520 then
      let (bytes, visited, next) ← readMetered tariff program width pos.pos count preflight pos.visited state
      framed tariff program width limit preflight (rest bytes) ⟨pos.pos + count, visited⟩ next
    else none

theorem ScanRead.flat_all {program : Bytes} {width limit : Nat} {script : ScanRead α}
    {property : α → Prop} (all : script.All property)
    {pos : ScanPosition} {out : Result α} (ran : script.flat program width limit pos = some out) :
    property out.1 := by
  induction script generalizing pos with
  | done =>
    cases ran
    exact all
  | reject => cases ran
  | skip count next ih =>
    simp only [flat] at ran
    split at ran
    · exact ih all ran
    · contradiction
  | take count next ih =>
    simp only [flat] at ran
    split at ran
    · exact ih _ (all _) ran
    · contradiction
theorem ScanRead.flat_bounds (program : Bytes) (width limit : Nat) (script : ScanRead α)
    (pos : ScanPosition) (inside : pos.pos ≤ limit) (frontier : pos.visited ≤ frameCount pos.pos width)
    (result : Result α) (ran : script.flat program width limit pos = some result) :
    pos.pos ≤ result.2.pos ∧ result.2.pos ≤ limit ∧
      pos.visited ≤ result.2.visited ∧ result.2.visited ≤ frameCount result.2.pos width := by
  induction script generalizing pos with
  | done =>
    cases ran
    exact ⟨Nat.le_refl _, inside, Nat.le_refl _, frontier⟩
  | reject => cases ran
  | skip count rest ih =>
    simp only [flat] at ran
    split at ran
    · rename_i inRange
      have bound : pos.pos + count ≤ limit := by omega
      obtain ⟨pc, limit', seen, prefix'⟩ := ih {pos with pos := pos.pos + count} bound
        (Nat.le_trans frontier (frameCount_mono width (Nat.le_add_right _ _))) ran
      exact ⟨Nat.le_trans (Nat.le_add_right _ _) pc, limit', seen, prefix'⟩
    · contradiction
  | take count rest ih =>
    simp only [flat] at ran
    split at ran
    · rename_i inRange
      have bound : pos.pos + count ≤ limit := by have := inRange.1; omega
      obtain ⟨lower, upper⟩ := sweptCursor_bounds width pos.pos count pos.visited frontier
      obtain ⟨pc, limit', seen, prefix'⟩ := ih _ _ bound upper ran
      exact ⟨Nat.le_trans (Nat.le_add_right _ _) pc, limit', Nat.le_trans lower seen, prefix'⟩
    · contradiction

/-- Any forward operand-reading script shares the reference reader's
acceptance and bytes when its frame prefix can be validated. Meter failure
anywhere in the script is precisely failure to complete that prefix. -/
theorem ScanRead.framed_eq_sweep (tariff : Nat → Option FrameTariff) (program : Bytes)
    (width limit : Nat) (script : ScanRead α) (pos : ScanPosition) (state : ReadMeter)
    (minimum : 520 ≤ width) (bounded : limit ≤ program.length) (inside : pos.pos ≤ limit)
    (frontier : pos.visited ≤ frameCount pos.pos width) (resident : PrefixResident pos.visited state) :
    script.framed tariff program width limit true pos state = (do
      let (value, atEnd) ← script.flat program width limit pos
      let final ← through (loadFrame tariff) atEnd.visited pos.visited state
      pure (value, atEnd, final)) := by
  induction script generalizing pos state with
  | done value => simp [framed, flat, through, through.run, Bind.bind, Option.bind, pure]
  | reject => rfl
  | skip count rest ih =>
    by_cases allowed : count ≤ limit - pos.pos
    · simp only [framed, flat, if_pos allowed]
      exact ih _ state (by change pos.pos + count ≤ limit; omega)
        (Nat.le_trans frontier (frameCount_mono width (Nat.le_add_right _ _))) resident
    · simp [framed, flat, allowed]
  | take count rest ih =>
    by_cases allowed : count ≤ limit - pos.pos ∧ count ≤ 520
    · let bytes := (program.drop pos.pos).take count
      let nextPos : ScanPosition := ⟨pos.pos + count, sweptCursor width pos.pos count pos.visited⟩
      have fits : nextPos.pos ≤ limit := by change pos.pos + count ≤ limit; have := allowed.1; omega
      have within : pos.pos + count ≤ program.length := Nat.le_trans fits bounded
      obtain ⟨incr, prefixBound⟩ := sweptCursor_bounds width pos.pos count pos.visited frontier
      simp only [flat, framed, if_pos allowed]
      rw [read_preflight_sweep tariff program width pos.pos count pos.visited state minimum
        allowed.2 within frontier resident]
      change _ = (do
          let (value, finalPos) ← (rest bytes).flat program width limit nextPos
          let final ← through (loadFrame tariff) finalPos.visited pos.visited state
          pure (value, finalPos, final))
      cases parsed : (rest bytes).flat program width limit nextPos with
      | none =>
        cases swept : through (loadFrame tariff) nextPos.visited pos.visited state with
        | none => rfl
        | some first =>
          have kept := through_resident resident incr swept
          have eq := ih bytes nextPos first fits prefixBound kept
          simpa only [Bind.bind, Option.bind, swept, Option.map_some, parsed] using eq
      | some hit =>
        obtain ⟨value, finalPos⟩ := hit
        have moved := (flat_bounds program width limit (rest bytes) nextPos fits prefixBound _ parsed).2.2.1
        simp only [Bind.bind, Option.bind_some]
        rw [through_append (loadFrame tariff) pos.visited nextPos.visited finalPos.visited state
          incr moved]
        cases swept : through (loadFrame tariff) nextPos.visited pos.visited state with
        | none => rfl
        | some first =>
          have kept := through_resident resident incr swept
          have eq := ih bytes nextPos first fits prefixBound kept
          simpa only [Bind.bind, Option.bind, swept, Option.map_some, parsed] using eq
    · simp [framed, flat, allowed]

/-- Parse the same actions over the contiguous bytes and record the
requests the reader will issue. Execution can seek to the first frame
of an operand, while the structural walk validates any skipped prefix. -/
def ScanRead.trace (program : Bytes) (width limit : Nat) (preflight : Bool) :
    ScanRead α → ScanPosition → Option (α × ScanPosition × List MeterEvent)
  | .done value, pos => some (value, pos, [])
  | .reject, _ => none
  | .skip count rest, pos =>
    if count ≤ limit - pos.pos then trace program width limit preflight rest {pos with pos := pos.pos + count}
    else none
  | .take count rest, pos => do
    if count ≤ limit - pos.pos ∧ count ≤ 520 then
      let (events, visited) := readEvents program width pos.pos count preflight pos.visited
      let (value, final, more) ← trace program width limit preflight
        (rest ((program.drop pos.pos).take count)) ⟨pos.pos + count, visited⟩
      pure (value, final, events ++ more)
    else none

theorem ScanRead.trace_bind (program : Bytes) (width limit : Nat) (preflight : Bool)
    (script : ScanRead α) (next : α → ScanRead β) (pos : ScanPosition) :
    (script.bind next).trace program width limit preflight pos = (do
      let (value, middle, first) ← script.trace program width limit preflight pos
      let (result, final, last) ← (next value).trace program width limit preflight middle
      pure (result, final, first ++ last)) := by
  induction script generalizing pos with
  | done value =>
    simp only [bind, trace, Bind.bind, Option.bind_some, List.nil_append]
    cases (next value).trace program width limit preflight pos <;> rfl
  | reject => rfl
  | skip count rest ih =>
    by_cases fits : count ≤ limit - pos.pos
    · simp only [bind, trace, if_pos fits]
      exact ih _
    · simp [bind, trace, fits]
  | take count rest ih =>
    by_cases fits : count ≤ limit - pos.pos ∧ count ≤ 520
    · let bytes := (program.drop pos.pos).take count
      let read := readEvents program width pos.pos count preflight pos.visited
      let middle : ScanPosition := ⟨pos.pos + count, read.2⟩
      simp only [bind, trace, if_pos fits, ih]
      cases (rest bytes).trace program width limit preflight middle with
      | none =>
        simp only [Bind.bind, Option.bind_none]
      | some parsed =>
        obtain ⟨value, n, first⟩ := parsed
        simp only [Bind.bind, Option.bind_some, pure]
        cases (next value).trace program width limit preflight n <;> simp [Option.bind, List.append_assoc]
    · simp [bind, trace, fits]

/-- For a successful contiguous parse, the same reads through the frame
source succeed exactly when their trace is affordable and all requested
frames are available. The two readers return the same operand values. -/
theorem ScanRead.framed_eq_trace (tariff : Nat → Option FrameTariff) (program : Bytes)
    (width limit : Nat) (preflight : Bool) (script : ScanRead α) (pos : ScanPosition) (state : ReadMeter)
    (minimum : 520 ≤ width) (bounded : limit ≤ program.length) (inside : pos.pos ≤ limit) :
    script.framed tariff program width limit preflight pos state = (do
      let (value, final, events) ← script.trace program width limit preflight pos
      let paid ← runMeter tariff events state
      pure (value, final, paid)) := by
  induction script generalizing pos state with
  | done _ => cases state; rfl
  | reject => rfl
  | skip count rest ih =>
    by_cases range : count ≤ limit - pos.pos
    · simp only [framed, trace, if_pos range]
      exact ih _ state (by change pos.pos + count ≤ limit; omega)
    · simp [framed, trace, range]
  | take count rest ih =>
    by_cases range : count ≤ limit - pos.pos ∧ count ≤ 520
    · let bytes := (program.drop pos.pos).take count
      let read := readEvents program width pos.pos count preflight pos.visited
      let nextPos : ScanPosition := ⟨pos.pos + count, read.2⟩
      have fits : nextPos.pos ≤ limit := by change pos.pos + count ≤ limit; have := range.1; omega
      have readOK := read_meter_trace tariff program width pos.pos count preflight pos.visited state
        minimum range.2 (Nat.le_trans fits bounded)
      simp only [framed, trace, if_pos range, readOK]
      change (do
        let (v, n, paid) ← (runMeter tariff read.1 state).map (bytes, read.2, ·)
        (rest v).framed tariff program width limit preflight ⟨nextPos.pos, n⟩ paid) = (do
        let (value, final, events) ← (do
          let (v, fin, more) ← (rest bytes).trace program width limit preflight nextPos
          pure (v, fin, read.1 ++ more))
        let paid ← runMeter tariff events state
        pure (value, final, paid))
      cases next : (rest bytes).trace program width limit preflight nextPos with
      | none =>
        cases runMeter tariff read.1 state with
        | none => rfl
        | some paid =>
          have eq := ih bytes nextPos paid fits
          simpa only [next, Option.map_some, Bind.bind, Option.bind] using eq
      | some result =>
        obtain ⟨value, final, later⟩ := result
        simp only [Bind.bind, Option.bind_some, pure, runMeter_append]
        cases runMeter tariff read.1 state with
        | none => rfl
        | some paid =>
          have eq := ih bytes nextPos paid fits
          simpa only [next, Option.map_some, Bind.bind, Option.bind_some, pure] using eq
    · simp [framed, trace, range]

theorem ScanRead.trace_bounds (program : Bytes) (width limit : Nat) (preflight : Bool)
    (script : ScanRead α) (pos : ScanPosition) (inside : pos.pos ≤ limit)
    {value : α} {final : ScanPosition} {events : List MeterEvent}
    (ran : script.trace program width limit preflight pos = some (value, final, events)) :
    pos.pos ≤ final.pos ∧ final.pos ≤ limit := by
  induction script generalizing pos events with
  | done => cases ran; exact ⟨Nat.le_refl _, inside⟩
  | reject => cases ran
  | skip count next ih =>
    simp only [trace] at ran
    split at ran
    · rename_i range
      have fits : pos.pos + count ≤ limit := by omega
      obtain ⟨monotone, bound⟩ := ih _ fits ran
      exact ⟨Nat.le_trans (Nat.le_add_right _ _) monotone, bound⟩
    · contradiction
  | take count next ih =>
    simp only [trace] at ran
    split at ran
    · rename_i range
      have fits : pos.pos + count ≤ limit := by have := range.1; omega
      let after : ScanPosition :=
        ⟨pos.pos + count, (readEvents program width pos.pos count preflight pos.visited).2⟩
      cases read : (next ((program.drop pos.pos).take count)).trace program width limit preflight after with
      | none => simp [after, read] at ran
      | some result =>
        obtain ⟨v, endPos, later⟩ := result
        change ((next ((program.drop pos.pos).take count)).trace program width limit preflight after >>= _) =
          some (value, final, events) at ran
        rw [read] at ran
        cases ran
        obtain ⟨monotone, bound⟩ := ih _ _ fits read
        exact ⟨Nat.le_trans (Nat.le_add_right _ _) monotone, bound⟩
    · contradiction

end RegScript.CSource.Lookback
