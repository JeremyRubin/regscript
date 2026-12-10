import RegScript.CSourceLookbackSweep

namespace RegScript.CSource.Lookback

open LZ4Block (Bytes)

/-- Operand-reading actions of the structural and signature-site walks.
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
def ScanRead.framed (tariff : Nat → Option FrameTariff) (program : Bytes) (width limit : Nat) :
    ScanRead α → ScanPosition → ReadMeter → Option (α × ScanPosition × ReadMeter)
  | .done value, pos, state => some (value, pos, state)
  | .reject, _, _ => none
  | .skip count rest, pos, state =>
    if count ≤ limit - pos.pos then
      framed tariff program width limit rest {pos with pos := pos.pos + count} state
    else none
  | .take count rest, pos, state => do
    if count ≤ limit - pos.pos ∧ count ≤ 520 then
      let (bytes, visited, next) ← readMetered tariff program width pos.pos count true pos.visited state
      framed tariff program width limit (rest bytes) ⟨pos.pos + count, visited⟩ next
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
    script.framed tariff program width limit pos state = (do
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

end RegScript.CSource.Lookback
