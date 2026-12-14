import RegScript.CSourceLookbackScanHeader
import RegScript.CSourceLookbackExecutionRead

namespace RegScript.CSource.Lookback

open VM

private def literalDeclarations (file : String) : IO (List String × List String) :=
  withExperimentalInterpreter file fun interpreter => do
    let flags := #["-D_FORTIFY_SOURCE=0"]
    let functions := [("rs_policy_op", "policy.c"), ("rs_write_value", "memory.c"),
      ("write_cell", "memory.c")]
    let staged ← functions.mapM fun (name, unit) =>
      clangDefinition name file (interpreter / unit).toString flags
    let base ← functions.mapM fun (name, unit) => clangDefinition name file unit flags
    return (staged, base)

local elab "literalSources!" : term => do
  let declarations ← literalDeclarations (← Lean.getFileName)
  return Lean.toExpr declarations

private def literalSources : List String × List String := literalSources!

theorem literal_source : literalSources.1 = literalSources.2 := rfl

/-- The CONST policy arm starts here after reading its opcode and kind.
It debits the literal's length before borrowing the span, then copies
that value to the destination before the reader is used again. -/
def framedConst (abi : Charge.SizeABI) (tariff : Nat → Option FrameTariff) (program : Bytes)
    (width limit dst : Nat) (pos : ScanPosition) (state : ReadMeter) (m : Machine) :
    Option (Machine × ScanPosition × ReadMeter) := do
  let (count, start, head) ← compactRead.framed tariff program width limit false pos state
  if count > 520 then none else
    let charged ← runMeter tariff [.vm (Charge.spanUnits abi count 8)] head
    let (value, next, visited, ready) ← takeMetered tariff program width start.pos limit count
      true false start.visited charged
    let written ← ({m with work := ready.work} : Machine).write dst value
    pure (written, ⟨next, visited⟩, ready)

def constTrace (program : Bytes) (width limit : Nat) (pos : ScanPosition) :
    Option (Bytes × ScanPosition × List MeterEvent) := do
  let (count, start, head) ← compactRead.trace program width limit false pos
  if count > 520 ∨ limit - start.pos < count then none else
    let (events, visited) := readEvents program width start.pos count false start.visited
    pure ((program.drop start.pos).take count, ⟨start.pos + count, visited⟩,
      head ++ [.vm (VM.units count)] ++ events)

/-- A framed CONST installs the same value as the contiguous reader.
The meter accounts separately for fetching its length, the opcode's
literal debit, and materializing the exact literal bytes. -/
theorem framed_const_trace (abi : Charge.SizeABI) (tariff : Nat → Option FrameTariff)
    (program : Bytes) (width limit dst : Nat) (pos : ScanPosition) (state : ReadMeter) (m : Machine)
    (minimum : 520 ≤ width) (backed : limit ≤ program.length) (inside : pos.pos ≤ limit) :
    framedConst abi tariff program width limit dst pos state m = (do
      let (value, next, events) ← constTrace program width limit pos
      let ready ← runMeter tariff events state
      let written ← ({m with work := ready.work} : Machine).write dst value
      pure (written, next, ready)) := by
  unfold framedConst constTrace
  rw [ScanRead.framed_eq_trace tariff program width limit false compactRead pos state minimum backed inside]
  cases parsed : compactRead.trace program width limit false pos with
  | none => rfl
  | some header =>
    obtain ⟨count, start, head⟩ := header
    have headerFits := (ScanRead.trace_bounds program width limit false compactRead pos inside parsed).2
    simp only [Bind.bind, Option.bind_some]
    by_cases wide : 520 < count
    · simp only [if_pos (Or.inl wide)]
      cases runMeter tariff head state <;> simp [wide, Option.bind]
    · by_cases short : limit - start.pos < count
      · simp only [if_pos (Or.inr short)]
        cases runMeter tariff head state with
        | none => rfl
        | some first =>
          simp only [Option.bind_some, pure, if_neg wide]
          cases runMeter tariff [.vm (Charge.spanUnits abi count 8)] first <;>
            simp [takeMetered, short, Option.bind]
      · have fit : start.pos + count ≤ limit := by omega
        have cost := Charge.spanUnits_eq abi count (Nat.le_of_not_gt wide)
        have admissible : ¬(520 < count ∨ limit - start.pos < count) := fun fail => fail.elim wide short
        simp only [if_neg admissible]
        cases reads : readEvents program width start.pos count false start.visited with
        | mk body visited =>
          simp only [pure, Option.bind_some, runMeter_append]
          cases runMeter tariff head state with
          | none => rfl
          | some first =>
            simp only [Bind.bind, Option.bind_some, if_neg wide, cost]
            cases runMeter tariff [.vm (VM.units count)] first with
            | none => rfl
            | some charged =>
              simp only [Option.bind_some]
              rw [take_meter_trace tariff program width start.pos limit count false start.visited
                charged minimum (Nat.le_of_not_gt wide) fit backed, reads]
              cases runMeter tariff body charged <;> rfl

end RegScript.CSource.Lookback
