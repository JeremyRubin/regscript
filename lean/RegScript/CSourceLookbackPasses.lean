import RegScript.CSourceLookbackSchedule
import RegScript.NativeReceipt

namespace RegScript.CSource.Lookback

theorem passes_source :
    passSources = (r#"static Outcome walk_layout(Machine *m, RsSpan program, Layout *layout) {
    RsCodeSource *code = m->code_source;
    if (!code)
        return walk(m, program, 1, layout);
    code->decoded_through = 0;
    code->preflight = 1;
    Outcome status = walk(m, program, 1, layout);
    if (status == COMPLETE && !lookback_through(code, code->frames))
        status = INVALID;
    code->decoded_through = code->frames;
    code->preflight = 0;
    return status;
}"#, r#"static _Bool walk_lookback(Machine *m, RsSpan program, uint8_t *cache, size_t capacity, RsLookbackStats *stats) {
    RsCodeSource code = {.machine = m, .input = program, .cache = cache, .resident_index = 4294967295U, .preflight = 1};
    if (!lookback_index(&code, capacity))
        return 0;
    m->code_source = &code;
    RsSpan decoded = {((void *)0), code.length};
    Outcome status = walk(m, decoded, 1, ((void *)0));
    _Bool valid = 0;
    if (status != INVALID && lookback_through(&code, code.frames)) {
        if (status == SUCCESS_MARKER) {
            valid = 1;
        } else {
            code.preflight = 0;
            memset(m->w->length, 0, RS_REGISTERS * sizeof (m->w->length[0]));
            valid = walk(m, decoded, 0, ((void *)0)) == COMPLETE && !m->main_count && !m->alt_count && m->stream.pos == m->stream.bytes.len;
        }
    }
    if (stats)
        *stats = code.stats;
    m->code_source = ((void *)0);
    return valid;
}"#, r#"_Bool rs_verify_lookback(RsWorkspace *w, const RsVerifier *v, const RsSpan *items, size_t count, RsResult *result, uint8_t *cache, size_t capacity, RsLookbackStats *stats) {
    return verify_with_cache(w, v, items, count, result, cache, capacity, stats, 1);
}"#) := rfl

/-- Starting a layout sweep preserves the resident frame. Completing its
unvisited suffix has the same cache and work effects as a full sweep from
that resident, even when the final operands require no layout reads. -/
theorem layout_completion (tariff : Nat → Option FrameTariff) (frames visited : Nat)
    (state : ReadMeter) (ordered : visited ≤ frames) :
    (through (loadFrame tariff) visited 0 state >>= through (loadFrame tariff) frames visited) =
      runMeter tariff (frameEvents 0 frames) state := by
  rw [← through_append (loadFrame tariff) 0 visited frames state (Nat.zero_le _) ordered,
    through_meter, Nat.sub_zero]

inductive ScanEnd where
  | invalid
  | marker
  | complete

/-- Projection after witness admission and index construction. The scan
supplies its emitted events and validation cursor. Execution supplies its
events and final checks only when structural scanning completes normally. -/
structure PassTrace where
  scanned : ScanEnd
  scanEvents : List MeterEvent
  decodedThrough : Nat
  execution : Option (List MeterEvent)

def acceptedEvents (trace : PassTrace) (frames : Nat) : Option (List MeterEvent) :=
  let suffix := frameEvents trace.decodedThrough (frames - trace.decodedThrough)
  match trace.scanned with
  | .invalid => none
  | .marker => some (trace.scanEvents ++ suffix)
  | .complete => trace.execution.map (fun events => trace.scanEvents ++ suffix ++ events)

private def publish (budget : Nat) (state : Option ReadMeter) : Native.Receipt :=
  match state with
  | none => ⟨false, 0, 0⟩
  | some final => ⟨true, budget - final.work, final.work⟩

/-- Project the framed path, keeping cleanup failure and rejection visible
in the public receipt. On SUCCESS, the suffix is still visited and paid. -/
def passReceipt (tariff : Nat → Option FrameTariff) (budget frames : Nat)
    (trace : PassTrace) (cleanup : Bool) : Native.Receipt :=
  publish budget (do
    if !cleanup then none else
      match trace.scanned with
      | .invalid => none
      | tag => do
        let indexed ← runMeter tariff [.vm frames] ⟨none, budget⟩
        let scanned ← runMeter tariff trace.scanEvents indexed
        let ready ← through (loadFrame tariff) frames trace.decodedThrough scanned
        match tag with
        | .marker => some ready
        | .complete => trace.execution >>= fun events => runMeter tariff events ready
        | .invalid => none)

/-- Given the events emitted by the two walks, the framed path's projected
receipt uses exactly their combined meter, including the index charge and
the scan's suffix. This theorem leaves generation of the opcode trace as
the interface to the patched walker. -/
theorem pass_receipt_trace (tariff : Nat → Option FrameTariff) (budget frames : Nat)
    (trace : PassTrace) (cleanup : Bool) :
    passReceipt tariff budget frames trace cleanup =
      publish budget (do
        if !cleanup then none else
          let events ← acceptedEvents trace frames
          runMeter tariff (.vm frames :: events) ⟨none, budget⟩) := by
  cases trace with
  | mk tag scan cursor execution =>
    cases cleanup <;> cases tag
    all_goals simp only [passReceipt, acceptedEvents]
    all_goals try rfl
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, Bind.bind, Option.bind, through_meter]
      rw [show MeterEvent.vm frames :: (scan ++ frameEvents cursor (frames - cursor)) =
        ([.vm frames] ++ scan) ++ frameEvents cursor (frames - cursor) by simp]
      simp only [runMeter_append, Bind.bind, Option.bind]
      cases runMeter tariff [.vm frames] ⟨none, budget⟩ with
      | none => rfl
      | some indexed =>
        cases hs : runMeter tariff scan indexed with
        | none => simp only [hs]
        | some scanned =>
          simp only [hs]
          cases runMeter tariff (frameEvents cursor (frames - cursor)) scanned <;> rfl
    · cases execution <;>
        simp only [Bool.not_true, Bool.false_eq_true, if_false, Bind.bind, Option.bind,
          through_meter, Option.map_none, Option.map_some]
      · cases h : runMeter tariff [.vm frames] ⟨none, budget⟩ with
        | none => rfl
        | some indexed =>
          cases hs : runMeter tariff scan indexed with
          | none => simp only [hs]
          | some scanned =>
            simp only [hs]
            cases runMeter tariff (frameEvents cursor (frames - cursor)) scanned <;> rfl
      · rename_i events
        rw [show MeterEvent.vm frames :: (scan ++ frameEvents cursor (frames - cursor) ++ events) =
          (([.vm frames] ++ scan) ++ frameEvents cursor (frames - cursor)) ++ events by simp]
        simp only [runMeter_append, Bind.bind, Option.bind]
        cases runMeter tariff [.vm frames] ⟨none, budget⟩ with
        | none => rfl
        | some indexed =>
          cases hs : runMeter tariff scan indexed with
          | none => simp only [hs]
          | some scanned => simp only [hs]

/-- The receipt reports the exact bill on success. An unaffordable bill,
including an unpaid suffix after a marker, returns the rejection receipt. -/
theorem pass_receipt_bill (tariff : Nat → Option FrameTariff) (budget frames : Nat)
    (trace : PassTrace) (events : List MeterEvent) (final : Option Nat) (spent : Nat)
    (accepted : acceptedEvents trace frames = some events)
    (billed : bill tariff (.vm frames :: events) none = some (final, spent)) :
    passReceipt tariff budget frames trace true =
      if spent ≤ budget then ⟨true, spent, budget - spent⟩ else ⟨false, 0, 0⟩ := by
  rw [pass_receipt_trace]
  simp only [Bool.not_true, Bool.false_eq_true, if_false, accepted, Bind.bind, Option.bind]
  unfold runMeter
  rw [meter_eq_bill]
  simp only [billed, Bind.bind, Option.bind]
  by_cases enough : spent ≤ budget
  · simp [enough, publish, show budget - (budget - spent) = spent by omega]
  · simp [enough, publish]

end RegScript.CSource.Lookback
