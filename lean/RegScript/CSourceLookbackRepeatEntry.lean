import RegScript.CSourceLookbackExecutionRead
import RegScript.CSourceLookbackRepeat
import RegScript.CSourceWideRepeat
import RegScript.CSourceCharge
import RegScript.LookbackExecutionMeter

namespace RegScript.CSource.Lookback

open LZ4Block (Bytes)

private def repeatChargeDeclarations (file : String) : IO (String × List String × List String) :=
  withExperimentalInterpreter file fun interpreter => do
    let flags := #["-D_FORTIFY_SOURCE=0"]
    let patched name := clangDefinition name file (interpreter / "verify.c").toString flags
    let shared := ["units", "debit"]
    return (← patched "charge_repeat", ← shared.mapM patched,
      ← shared.mapM fun name => clangDefinition name file "verify.c" flags)

local elab "repeatChargeSources!" : term => do
  let declarations ← repeatChargeDeclarations (← Lean.getFileName)
  return Lean.toExpr declarations

private def repeatChargeSources : String × List String × List String := repeatChargeSources!

theorem repeat_charge_source : repeatChargeSources.1 =
    r#"static _Bool charge_repeat(Machine *m, uint32_t length) {
    return length && debit(m, units(length, 8));
}"# ∧ repeatChargeSources.2.1 = repeatChargeSources.2.2 := ⟨rfl, rfl⟩

private def repeatWidth (wide : Bool) : Nat := if wide then 3 else 1

private def repeatOperand (wide : Bool) (bytes : Bytes) : Option UInt32 :=
  match wide, bytes with
  | false, [size] => some size.toUInt32
  | true, [lo, mid, hi] => some (WideRepeat.cLength lo mid hi)
  | _, _ => none

private def repeatOpcode : Bytes → Option Bool
  | [0x50] => some false
  | [0x51] => some true
  | _ => none

/-- Entry of the repeat arm of `walk_header` in execution mode. A read
that fails, including a truncated ordinal or length, prevents the next
read and charge. The result names the body start and the saved C frame. -/
def repeatEntry (abi : Charge.SizeABI) (tariff : Nat → Option FrameTariff) (program : Bytes)
    (width pos limit loops cursor : Nat) (outer : UInt8) (state : ReadMeter) :
    Option (Nat × WideFrame × ReadMeter) := do
  let (header, next, seen, afterHeader) ← takeMetered tariff program width pos limit 1
    true false cursor state
  let wide ← repeatOpcode header
  let dispatched ← runMeter tariff [.vm 1] afterHeader
  if 4 ≤ loops then none else
    let ([last], fieldPos, seen, afterLast) ← takeMetered tariff program width next limit 1
      true false seen dispatched | none
    let (field, bodyPos, _, afterField) ← takeMetered tariff program width fieldPos limit
      (repeatWidth wide) true false seen afterLast
    let length ← repeatOperand wide field
    if length.toNat < (if wide then 256 else 1) ∨ limit - bodyPos < length.toNat then none else
      let paid ← runMeter tariff [.vm (Charge.spanUnits abi length.toNat 8)] afterField
      pure (bodyPos, enterFrame bodyPos.toUInt32 limit.toUInt32 length outer last false, paid)

private def repeatFrameEvents (program : Bytes) (width pos cursor : Nat) (wide : Bool) :
    List MeterEvent :=
  (seriesEvents program width false [1, 1, repeatWidth wide] pos cursor).1

def repeatEntryEvents (program : Bytes) (width pos cursor : Nat) (wide : Bool) (length : Nat) :
    List MeterEvent :=
  (readEvents program width pos 1 false cursor).1 ++ [.vm 1] ++
    (seriesEvents program width false [1, repeatWidth wide] (pos + 1) cursor).1 ++
    [.vm (VM.units length)]

/-- For a well-formed repeat header, the entry is equivalent to its
precise trace. It may still fail at the opcode debit, at a boundary-frame
refill or at the body debit. -/
theorem repeat_entry_trace (abi : Charge.SizeABI) (tariff : Nat → Option FrameTariff)
    (program : Bytes) (width pos limit loops cursor : Nat) (wide : Bool)
    (last outer : UInt8) (length : UInt32) (state : ReadMeter)
    (minimum : 520 ≤ width) (depth : loops < 4)
    (inside : limit ≤ program.length) (cap : limit ≤ 4000000)
    (opcode : repeatOpcode ((program.drop pos).take 1) = some wide)
    (ordinal : (program.drop (pos + 1)).take 1 = [last])
    (field : repeatOperand wide ((program.drop (pos + 2)).take (repeatWidth wide)) = some length)
    (nonempty : (if wide then 256 else 1) ≤ length.toNat)
    (fits : pos + 2 + repeatWidth wide + length.toNat ≤ limit) :
    repeatEntry abi tariff program width pos limit loops cursor outer state =
      (runMeter tariff (repeatEntryEvents program width pos cursor wide length.toNat) state).map
        fun paid => (pos + 2 + repeatWidth wide,
          enterFrame (pos + 2 + repeatWidth wide).toUInt32 limit.toUInt32 length outer last false, paid) := by
  have widthBound : repeatWidth wide ≤ 520 := by cases wide <;> decide
  have bodyDue := Charge.spanUnits_eq_bounded abi length.toNat (by omega)
  have afterLast : (pos + 1) + 1 = pos + 2 := by omega
  let ordinalEvents := (readEvents program width (pos + 1) 1 false cursor).1
  let lengthEvents := (readEvents program width (pos + 2) (repeatWidth wide) false cursor).1
  have events : repeatEntryEvents program width pos cursor wide length.toNat =
      (readEvents program width pos 1 false cursor).1 ++
        ([.vm 1] ++ (ordinalEvents ++ (lengthEvents ++ [.vm (VM.units length.toNat)]))) := by
    simp only [repeatEntryEvents, seriesEvents, readEvents_execution_cursor, List.append_nil,
      afterLast, List.append_assoc, ordinalEvents, lengthEvents]
  unfold repeatEntry
  rw [take_meter_trace tariff program width pos limit 1 false cursor state minimum (by decide)
    (by omega) inside, readEvents_execution_cursor, events, runMeter_append]
  cases runMeter tariff (readEvents program width pos 1 false cursor).1 state with
  | none => rfl
  | some afterHeader =>
    simp only [Option.map_some, Bind.bind, Option.bind_some, opcode, Nat.not_le.mpr depth, if_false]
    rw [runMeter_append tariff [.vm 1]]
    cases runMeter tariff [.vm 1] afterHeader with
    | none => rfl
    | some dispatched =>
      simp only [Bind.bind, Option.bind_some]
      rw [take_meter_trace tariff program width (pos + 1) limit 1 false cursor dispatched minimum
        (by decide) (by omega) inside, readEvents_execution_cursor, afterLast,
        runMeter_append tariff ordinalEvents]
      change _ = (Option.bind (runMeter tariff ordinalEvents dispatched) _).map _
      change ((runMeter tariff ordinalEvents dispatched).map _).bind _ = _
      cases runMeter tariff ordinalEvents dispatched with
      | none => rfl
      | some afterOrdinal =>
        simp only [Option.map_some, Option.bind_some, ordinal]
        rw [take_meter_trace tariff program width (pos + 2) limit (repeatWidth wide) false cursor
          afterOrdinal minimum widthBound (by omega) inside, readEvents_execution_cursor,
          runMeter_append tariff lengthEvents]
        change ((runMeter tariff lengthEvents afterOrdinal).map _).bind _ =
          (Option.bind (runMeter tariff lengthEvents afterOrdinal) _).map _
        cases runMeter tariff lengthEvents afterOrdinal with
        | none => rfl
        | some afterField =>
          simp only [Option.map_some, Option.bind_some, field, bodyDue]
          rw [if_neg (by omega)]
          cases runMeter tariff [.vm (VM.units length.toNat)] afterField <;> rfl

private theorem frame_requests_of_read (program : Bytes) (width pos count cursor : Nat) :
    frameRequests (readEvents program width pos count false cursor).1 =
      (readEvents program width pos count false cursor).1 ∧
    vmWork (readEvents program width pos count false cursor).1 = 0 := by
  simp only [readEvents, preparationEvents, Bool.false_eq_true, if_false, List.nil_append]
  split
  · simp [frameRequests, vmWork]
  · split <;> simp [frameRequests, vmWork]

private theorem frameRequests_append (front back : List MeterEvent) :
    frameRequests (front ++ back) = frameRequests front ++ frameRequests back := by
  induction front with
  | nil => rfl
  | cons ev rest ih => cases ev <;> simp [frameRequests, ih]

private theorem vmWork_append (front back : List MeterEvent) :
    vmWork (front ++ back) = vmWork front + vmWork back := by
  induction front with
  | nil => simp [vmWork]
  | cons ev rest ih => cases ev <;> simp [vmWork, ih, Nat.add_assoc]

/-- The charged entry requests the frames that intersect the header in
order. Splitting an operand at a frame boundary or refilling after a
rewind does not require a special header tariff. -/
theorem repeat_entry_meter (tariff : Nat → Option FrameTariff) (program : Bytes)
    (width pos cursor length : Nat) (wide : Bool) (state : ReadMeter)
    (minimum : 520 ≤ width) (fits : pos + 2 + repeatWidth wide ≤ program.length) :
    runMeter tariff (repeatEntryEvents program width pos cursor wide length) state =
      (runMeter tariff [.vm (1 + VM.units length)] state >>= fun paid =>
        through (loadFrame tariff) (frameCount (pos + 2 + repeatWidth wide) width)
          (pos / width) paid) := by
  have rearrange : runMeter tariff (repeatEntryEvents program width pos cursor wide length) state =
      runMeter tariff (.vm (1 + VM.units length) :: repeatFrameEvents program width pos cursor wide)
        state := by
    have same : meter tariff (repeatEntryEvents program width pos cursor wide length)
        state.resident state.work =
        meter tariff (.vm (1 + VM.units length) :: repeatFrameEvents program width pos cursor wide)
          state.resident state.work := by
      apply meter_vm_placement
      · simp only [repeatEntryEvents, repeatFrameEvents, seriesEvents, readEvents_execution_cursor,
          List.append_nil, frameRequests_append, frameRequests, (frame_requests_of_read ..).1,
          List.nil_append, List.append_assoc]
      · simp only [repeatEntryEvents, repeatFrameEvents, seriesEvents, readEvents_execution_cursor,
          List.append_nil, vmWork_append, vmWork, (frame_requests_of_read ..).2]
        omega
    simp only [runMeter, same]
  rw [rearrange, show MeterEvent.vm (1 + VM.units length) ::
    repeatFrameEvents program width pos cursor wide = [.vm (1 + VM.units length)] ++
      repeatFrameEvents program width pos cursor wide by rfl, runMeter_append]
  cases runMeter tariff [.vm (1 + VM.units length)] state with
  | none => rfl
  | some paid =>
    simp only [Bind.bind, Option.bind_some, repeatFrameEvents]
    have intervals := execution_series_frames tariff program width pos cursor
      [1, 1, repeatWidth wide] paid minimum
    cases wide <;> simp_all [repeatWidth] <;> omega

/-- Execute the charged header and all visits. A body receives the
logical decoded bounds, the current ordinal, and the incoming cache and
meter. Its result is the starting state of the next visit. -/
def repeatInstruction (abi : Charge.SizeABI) (tariff : Nat → Option FrameTariff)
    (program : Bytes) (width pos limit loops cursor : Nat) (outer : UInt8)
    (body : UInt32 → UInt32 → UInt8 → ReadMeter → Option ReadMeter) (state : ReadMeter) :
    Option (RepeatExit ReadMeter) := do
  let (start, frame, paid) ← repeatEntry abi tariff program width pos limit loops cursor outer state
  repeatVisits body frame.visits.toNat start.toUInt32 frame 0 paid

/-- A single C repeat is its metered entry followed by the ordinal fold.
The frame and meter are carried between visits, so the body can pay for
a refill whenever the previous visit evicts its next frame. -/
theorem repeat_instruction (abi : Charge.SizeABI) (tariff : Nat → Option FrameTariff)
    (program : Bytes) (width pos limit loops cursor : Nat) (wide : Bool)
    (last outer : UInt8) (length : UInt32) (state : ReadMeter)
    (body : UInt32 → UInt32 → UInt8 → ReadMeter → Option ReadMeter)
    (minimum : 520 ≤ width) (depth : loops < 4)
    (inside : limit ≤ program.length) (cap : limit ≤ 4000000)
    (opcode : repeatOpcode ((program.drop pos).take 1) = some wide)
    (ordinal : (program.drop (pos + 1)).take 1 = [last])
    (field : repeatOperand wide ((program.drop (pos + 2)).take (repeatWidth wide)) = some length)
    (nonempty : (if wide then 256 else 1) ≤ length.toNat)
    (fits : pos + 2 + repeatWidth wide + length.toNat ≤ limit) :
    let start := (pos + 2 + repeatWidth wide).toUInt32
    repeatInstruction abi tariff program width pos limit loops cursor outer body state = (do
      let paid ← runMeter tariff [.vm (1 + VM.units length.toNat)] state
      let ready ← through (loadFrame tariff) (frameCount (pos + 2 + repeatWidth wide) width)
        (pos / width) paid
      let done ← (List.range (last.toNat + 1)).foldlM
        (fun s i => body start (start + length) i.toUInt8 s) ready
      pure ⟨start + length, limit.toUInt32, outer, done⟩) := by
  dsimp only
  have range : (pos + 2 + repeatWidth wide).toUInt32.toNat + length.toNat ≤ limit.toUInt32.toNat := by
    rw [UInt32.toNat_ofNat_of_lt' (by change pos + 2 + repeatWidth wide < 2^32; omega),
      UInt32.toNat_ofNat_of_lt' (by change limit < 2^32; omega)]
    exact fits
  have limitBound : limit.toUInt32.toNat ≤ 4000000 := by
    rw [UInt32.toNat_ofNat_of_lt' (by change limit < 2^32; omega)]
    exact cap
  unfold repeatInstruction
  rw [repeat_entry_trace abi tariff program width pos limit loops cursor wide last outer length state
    minimum depth inside cap opcode ordinal field nonempty fits,
    repeat_entry_meter tariff program width pos cursor length.toNat wide state minimum (by omega)]
  cases runMeter tariff [.vm (1 + VM.units length.toNat)] state with
  | none => rfl
  | some paid =>
    simp only [Bind.bind, Option.bind_some]
    cases through (loadFrame tariff) (frameCount (pos + 2 + repeatWidth wide) width)
        (pos / width) paid with
    | none => rfl
    | some ready =>
      simp only [Option.map_some, Option.bind_some]
      rw [(enterFrame_exact _ _ _ outer last false range limitBound).2,
        if_neg Bool.false_ne_true,
        repeat_visits body _ _ _ outer last ready range limitBound]
      let start := (pos + 2 + repeatWidth wide).toUInt32
      cases (List.range (last.toNat + 1)).foldlM
          (fun s i => body start (start + length) i.toUInt8 s) ready <;> rfl

end RegScript.CSource.Lookback
