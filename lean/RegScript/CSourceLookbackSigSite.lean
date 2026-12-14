import RegScript.CSourceLookbackScan
import RegScript.CSourceLookbackExecutionRead

namespace RegScript.CSource.Lookback

open LZ4Block (Bytes)

private def signatureSiteDeclarations (file : String) : IO (String × String) :=
  withExperimentalInterpreter file fun interpreter => do
    let flags := #["-D_FORTIFY_SOURCE=0"]
    let base ← clangDefinition "signature_site" file "verify.c" flags
    let expected := base.replace "walk(m, program, 1, &layout)" "walk_layout(m, program, &layout)"
    if expected = base then
      throw (IO.userError "Expected the unframed layout call in signature_site")
    return (← clangDefinition "signature_site" file (interpreter / "verify.c").toString flags, expected)

local elab "signatureSiteSources!" : term => do
  let declarations ← signatureSiteDeclarations (← Lean.getFileName)
  return Lean.toExpr declarations

private def signatureSiteSources : String × String := signatureSiteSources!

/-- The framed handler uses the same site and destination checks and
invokes the framed layout pass in place of the base layout walk. -/
theorem signature_site_source : signatureSiteSources.1 = signatureSiteSources.2 := rfl

/-- SIGSITE starts the layout walk with the whole-program byte charge
already paid. Its executing reader remains at the next instruction. -/
def beginLayout (abi : Charge.SizeABI) (tariff : Nat → Option FrameTariff)
    (program : Bytes) (width pos limit cursor : Nat) (state : ReadMeter) :
    Option (Nat × Option UInt8 × ReadMeter) := do
  let ([selector], next, seen, operands) ← takeMetered tariff program width pos limit 1
    true false cursor state | none
  let (position, destination, ready) ←
    if selector = 0xff then some (next, none, operands)
    else if selector = 0xfe then do
      let ([dst], endPos, _, after) ← takeMetered tariff program width next limit 1
        true false seen operands | none
      if dst.toNat < 15 then some (endPos, some dst, after) else none
    else none
  let paid ← runMeter tariff [.vm (Charge.spanUnits abi program.length 8)] ready
  pure (position, destination, paid)

private def layoutReadSizes : Option UInt8 → List Nat
  | none => [1]
  | some _ => [1, 1]

/-- HERE and SAVE read just their own operands before paying for layout.
In SAVE a destination across a frame boundary pays for that frame first. -/
theorem begin_layout_trace (abi : Charge.SizeABI) (tariff : Nat → Option FrameTariff)
    (program : Bytes) (width pos limit cursor : Nat) (dst : Option UInt8) (state : ReadMeter)
    (minimum : 520 ≤ width) (inside : limit ≤ program.length) (cap : program.length ≤ 4000000)
    (fits : pos + (layoutReadSizes dst).sum ≤ limit)
    (selector : (program.drop pos).take 1 = [if dst.isSome then 0xfe else 0xff])
    (destination : ∀ d, dst = some d → d.toNat < 15 ∧
      (program.drop (pos + 1)).take 1 = [d]) :
    beginLayout abi tariff program width pos limit cursor state = (do
      let ready ← runMeter tariff (seriesEvents program width false (layoutReadSizes dst) pos cursor).1 state
      let paid ← runMeter tariff [.vm (VM.units program.length)] ready
      pure (pos + (layoutReadSizes dst).sum, dst, paid)) := by
  have charge := Charge.spanUnits_eq_bounded abi program.length cap
  have one : pos + 1 ≤ limit := by cases dst <;> simp [layoutReadSizes] at fits <;> omega
  unfold beginLayout
  rw [take_meter_trace tariff program width pos limit 1 false cursor state minimum (by decide)
    one inside, readEvents_execution_cursor]
  cases dst with
  | none =>
    simp only [layoutReadSizes, seriesEvents, List.append_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, Option.isSome_none, Bool.false_eq_true, if_false] at selector ⊢
    cases runMeter tariff (readEvents program width pos 1 false cursor).1 state with
    | none => rfl
    | some read =>
      simp only [Option.map_some, Bind.bind, Option.bind_some, selector, if_true, charge]
  | some d =>
    obtain ⟨reg, value⟩ := destination d rfl
    have two : pos + 1 + 1 ≤ limit := by simpa [layoutReadSizes, Nat.add_assoc] using fits
    simp only [layoutReadSizes, seriesEvents, List.append_nil, readEvents_execution_cursor,
      runMeter_append, Option.isSome_some, if_true] at selector ⊢
    cases runMeter tariff (readEvents program width pos 1 false cursor).1 state with
    | none => rfl
    | some read =>
      simp only [Option.map_some, Bind.bind, Option.bind_some, selector,
        show (0xfe : UInt8) ≠ 0xff by decide, if_false, if_true]
      rw [take_meter_trace tariff program width (pos + 1) limit 1 false cursor read minimum
        (by decide) two inside]
      cases runMeter tariff (readEvents program width (pos + 1) 1 false cursor).1 read with
      | none => rfl
      | some after =>
        simp only [Option.map_some, Option.bind_some, value, if_pos reg, charge,
          List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]

def finishLayout (tariff : Nat → Option FrameTariff) (frames : Nat) :
    Option (Wire.PreflightResult × ScanPosition × ReadMeter) → Option ReadMeter
  | some (.complete, pos, state) => through (loadFrame tariff) frames pos.visited state
  | _ => none

/-- A layout query on a structurally complete program visits all frames
in order. The suffix includes frames inside the trailing operands that
the layout parser skipped. The existing resident frame is retained at
entry, and insufficient work or an invalid frame rejects the query. -/
theorem layout_frame_sweep (tariff : Nat → Option FrameTariff) (program : Bytes)
    (width : Nat) (meter : ReadMeter) (minimum : 520 ≤ width) (pos : ScanPosition)
    (complete : FlatScan program width (initialScan program) (some (.complete, pos))) :
    ∃ scanned, FramedScan tariff program width (initialScan program) meter scanned ∧
      finishLayout tariff (frameCount program.length width) scanned =
        through (loadFrame tariff) (frameCount program.length width) 0 meter := by
  obtain ⟨flat, scanned, ran, actual, swept⟩ := structural_frame_sweep tariff program width meter minimum
  rw [ran.deterministic complete] at swept
  refine ⟨scanned, actual, ?_⟩
  have projection : ∀ outcome, finishLayout tariff (frameCount program.length width) outcome =
      (finishScan tariff (frameCount program.length width) outcome >>= fun (tag, final) =>
        match tag with | .complete => some final | _ => none) := by
    intro outcome
    cases outcome with
    | none => rfl
    | some value =>
      obtain ⟨tag, visited, state⟩ := value
      cases tag <;> simp only [finishLayout, finishScan] <;>
        cases through (loadFrame tariff) (frameCount program.length width) visited.visited state <;> rfl
  rw [projection, swept]
  cases through (loadFrame tariff) (frameCount program.length width) 0 meter <;> rfl

/-- After the opcode and policy kind have been read and the dispatch
charged, the remaining layout work is the operand reads, the decoded
program-length debit, and every frame in wire order. This proves the
meter effect of the query before checking its selected site and, for
SAVE, writing that site to the named register. -/
theorem sigsite_layout_meter (abi : Charge.SizeABI) (tariff : Nat → Option FrameTariff)
    (program : Bytes) (width pos limit cursor : Nat) (dst : Option UInt8) (state : ReadMeter)
    (minimum : 520 ≤ width) (inside : limit ≤ program.length) (cap : program.length ≤ 4000000)
    (fits : pos + (layoutReadSizes dst).sum ≤ limit)
    (selector : (program.drop pos).take 1 = [if dst.isSome then 0xfe else 0xff])
    (destination : ∀ d, dst = some d → d.toNat < 15 ∧
      (program.drop (pos + 1)).take 1 = [d]) (endPos : ScanPosition)
    (complete : FlatScan program width (initialScan program) (some (.complete, endPos))) :
    ∃ scan : ReadMeter → Option (Wire.PreflightResult × ScanPosition × ReadMeter),
      (∀ ready, FramedScan tariff program width (initialScan program) ready (scan ready)) ∧
      (do
        let (_, _, ready) ← beginLayout abi tariff program width pos limit cursor state
        finishLayout tariff (frameCount program.length width) (scan ready)) =
      runMeter tariff ((seriesEvents program width false (layoutReadSizes dst) pos cursor).1 ++
        [.vm (VM.units program.length)] ++ frameEvents 0 (frameCount program.length width)) state := by
  have path (ready : ReadMeter) := layout_frame_sweep tariff program width ready minimum endPos complete
  let scan := fun ready => Classical.choose (path ready)
  have ran (ready : ReadMeter) := Classical.choose_spec (path ready)
  refine ⟨scan, fun ready => (ran ready).1, ?_⟩
  rw [begin_layout_trace abi tariff program width pos limit cursor dst state minimum inside cap
    fits selector destination, runMeter_append, runMeter_append]
  cases runMeter tariff (seriesEvents program width false (layoutReadSizes dst) pos cursor).1 state with
  | none => rfl
  | some operands =>
    simp only [Bind.bind, Option.bind_some]
    cases runMeter tariff [.vm (VM.units program.length)] operands with
    | none => rfl
    | some ready =>
      have swept : finishLayout tariff (frameCount program.length width) (scan ready) = _ := (ran ready).2
      simp only [Option.bind_some, pure, swept, through_meter, Nat.sub_zero]

/-- The program-length debit covers a bound on structural scan steps
even for a query that rejects. Its last step is either a terminal result
or a failed read. Frame refills continue to use the same work meter. -/
theorem layout_scan_steps (tariff : Nat → Option FrameTariff) (program : Bytes) (width : Nat)
    (meter : ReadMeter) (count : Nat) (minimum : 520 ≤ width)
    (ran : ScanContinuations tariff program width (initialScan program) meter count) :
    count + 1 ≤ 592 * VM.units program.length + 2 := by
  have counted := initial_scan_continuations_bound tariff program width meter count minimum ran
  unfold VM.units
  omega

/-- Across repeated layout queries, their decoded-length debits also
bound total structural scanning when the cache makes some loads free. -/
theorem layout_steps_paid (length work : Nat) (steps : List Nat) (nonempty : 0 < length)
    (query : ∀ count ∈ steps, count ≤ 592 * VM.units length + 2)
    (paid : steps.length * VM.units length ≤ work) : steps.sum ≤ 594 * work := by
  have fee : 1 ≤ VM.units length := by unfold VM.units; omega
  have each : ∀ count ∈ steps, count ≤ 594 * VM.units length := by
    intro count member
    have h := query count member
    omega
  have total (counts : List Nat) (bound : ∀ count ∈ counts, count ≤ 594 * VM.units length) :
      counts.sum ≤ counts.length * (594 * VM.units length) := by
    induction counts with
    | nil => simp
    | cons head rest ih =>
      have first := bound head List.mem_cons_self
      have tail := ih (fun count member => bound count (List.mem_cons_of_mem _ member))
      simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have all := total steps each
  rw [Nat.mul_left_comm steps.length] at all
  exact Nat.le_trans all (Nat.mul_le_mul_left _ paid)

end RegScript.CSource.Lookback
