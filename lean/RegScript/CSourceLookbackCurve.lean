import RegScript.CSourceLookbackScanHeader
import RegScript.CSourceCurves

namespace RegScript.CSource.Lookback

open VM

private def loadCurveDeclarations (file : String) : IO (String × List String) :=
  withExperimentalInterpreter file fun interpreter => do
    let flags := #["-D_FORTIFY_SOURCE=0"]
    let unit := (interpreter / "policy.c").toString
    let machine ← clangDefinition "Machine" file unit flags
    return (← clangDefinition "load_curve" file unit flags,
      (machine.splitOn "\n").filter (·.startsWith "    uint8_t curve_descriptor["))

local elab "loadCurveSources!" : term => do
  let declarations ← loadCurveDeclarations (← Lean.getFileName)
  return Lean.toExpr declarations

private def loadCurveSources : String × List String := loadCurveSources!

theorem load_curve_source : loadCurveSources.1 =
    r#"static _Bool load_curve(Machine *m, Reader *r) {
    size_t start = r->pos;
    uint8_t width;
    if (!rs_byte(r, &width))
        return 0;
    if (width == 0) {
        uint64_t id;
        if (!rs_compact(r, &id) || id > 1)
            return 0;
        m->curve = (RsCurve){.id = (int)id, .width = id == 0 ? 32U : 66U};
        return 1;
    }
    RsSpan fields;
    if (width > 66 || !rs_take(r, 6U * width, &fields) || fields.data[0] == 0)
        return 0;
    RsSpan descriptor;
    if (r->code) {
        m->curve_descriptor[0] = width;
        memcpy(m->curve_descriptor + 1, fields.data, fields.len);
        descriptor = (RsSpan){m->curve_descriptor, 1 + fields.len};
    } else {
        descriptor = (RsSpan){r->bytes.data + start, 1 + fields.len};
    }
    size_t limbs = units(width, 8);
    if (!debit(m, units(descriptor.len, 8) + 4 * limbs * limbs))
        return 0;
    if (!m->v->domain || !m->v->domain(m->v->user, descriptor))
        return 0;
    m->curve = (RsCurve){.id = -1, .width = width, .descriptor = descriptor};
    return 1;
}"# := rfl

def curveDescriptorCapacity : Nat := 1 + 6 * 66

theorem curve_descriptor_source : loadCurveSources.2 =
    [s!"    uint8_t curve_descriptor[{curveDescriptorCapacity}];"] := by decide +kernel

/-- The frame reader may overwrite the cache or its split-read scratch on
the next request. LOADCURVE writes the descriptor into a distinct Machine
member and passes that span to the domain provider. -/
def copyCurveDescriptor (width : UInt8) (fields storage : Bytes) : Bytes :=
  width :: (fields ++ storage.drop (1 + fields.length))

theorem copy_curve_descriptor (width : UInt8) (fields storage : Bytes)
    (bound : width.toNat ≤ 66) (size : fields.length = 6 * width.toNat)
    (capacity : storage.length = curveDescriptorCapacity) :
    (copyCurveDescriptor width fields storage).length = storage.length ∧
      (copyCurveDescriptor width fields storage).take (1 + fields.length) = width :: fields := by
  have fits : 1 + fields.length ≤ storage.length := by
    rw [capacity, curveDescriptorCapacity, size]
    omega
  constructor
  · simp only [copyCurveDescriptor, List.length_cons, List.length_append, List.length_drop]
    omega
  · rw [Nat.add_comm, copyCurveDescriptor, List.take_succ_cons, List.take_left]

private def curveFieldsRead (width : UInt8) : ScanRead (UInt8 × Bytes) := do
  if width = 0 then
    let id ← compactRead
    if id ≤ 1 then pure (width, [id.toUInt8]) else .reject
  else if width.toNat ≤ 66 then
    let fields ← .take (6 * width.toNat) pure
    if fields.head? = some 0 then .reject else pure (width, fields)
  else .reject

def curveOperandRead : ScanRead (UInt8 × Bytes) := byteRead.bind curveFieldsRead

private theorem curve_fields_fit (program : Bytes) (frameWidth limit : Nat) (pos : ScanPosition)
    (width value : UInt8) (fields : Bytes) {next events} (inside : pos.pos ≤ limit)
    (backed : limit ≤ program.length)
    (parsed : (curveFieldsRead width).trace program frameWidth limit false pos =
      some ((value, fields), next, events)) (explicit : value ≠ 0) :
    value.toNat ≤ 66 ∧ fields.length = 6 * value.toNat := by
  unfold curveFieldsRead at parsed
  split at parsed
  · rename_i named
    change (compactRead.bind _).trace program frameWidth limit false pos = _ at parsed
    rw [ScanRead.trace_bind] at parsed
    cases idRead : compactRead.trace program frameWidth limit false pos with
    | none => simp [idRead] at parsed
    | some decoded =>
      obtain ⟨id, middle, first⟩ := decoded
      simp only [idRead, Bind.bind, Option.bind_some] at parsed
      by_cases allowed : id ≤ 1 <;> simp_all [ScanRead.trace, pure]
  · split at parsed
    · rename_i small
      change (ScanRead.take (6 * width.toNat) (fun bytes =>
        if bytes.head? = some 0 then .reject else .done (width, bytes))).trace
          program frameWidth limit false pos = _ at parsed
      rw [ScanRead.trace] at parsed
      split at parsed
      · rename_i fits
        split at parsed
        by_cases zero : ((program.drop pos.pos).take (6 * width.toNat)).head? = some 0
        · simp [zero, ScanRead.trace] at parsed
        · simp only [ScanRead.trace, Bind.bind, Option.bind_some, pure, Option.some.injEq,
            Prod.mk.injEq, if_neg zero] at parsed
          obtain ⟨⟨rfl, rfl⟩, _⟩ := parsed
          rw [List.length_take, List.length_drop, Nat.min_eq_left (by have := fits.1; omega)]
          exact ⟨small, rfl⟩
      · contradiction
    · cases parsed

/-- An explicit descriptor, including its leading width byte, fits the
Machine member for every operand accepted by the framed reader. -/
theorem curve_operand_copy (program : Bytes) (frameWidth limit : Nat) (pos : ScanPosition)
    (width : UInt8) (fields storage : Bytes) {next events} (inside : pos.pos ≤ limit)
    (backed : limit ≤ program.length) (capacity : storage.length = curveDescriptorCapacity)
    (parsed : curveOperandRead.trace program frameWidth limit false pos =
      some ((width, fields), next, events)) (explicit : width ≠ 0) :
    (copyCurveDescriptor width fields storage).length = storage.length ∧
      (copyCurveDescriptor width fields storage).take (1 + fields.length) = width :: fields := by
  rw [curveOperandRead, ScanRead.trace_bind] at parsed
  cases read : byteRead.trace program frameWidth limit false pos with
  | none => simp [read] at parsed
  | some got =>
    obtain ⟨tag, middle, eventsBefore⟩ := got
    have here := (ScanRead.trace_bounds program frameWidth limit false byteRead pos inside read).2
    simp only [read, Bind.bind, Option.bind_some] at parsed
    cases rest : (curveFieldsRead tag).trace program frameWidth limit false middle with
    | none => simp [rest] at parsed
    | some got =>
      obtain ⟨args, after, later⟩ := got
      simp only [rest, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at parsed
      obtain ⟨rfl, rfl, rfl⟩ := parsed
      obtain ⟨sized, exactLength⟩ := curve_fields_fit program frameWidth limit middle tag width fields
        here backed rest explicit
      exact copy_curve_descriptor width fields storage sized exactLength capacity

structure FramedCurve where
  pos : ScanPosition
  meter : ReadMeter
  machine : Machine
  arg : Curves.CurveArg
  storage : Bytes

private def applyCurve (provider : Curves.Provider) (machine : Machine) (width : UInt8)
    (fields storage : Bytes) (pos : ScanPosition) (state : ReadMeter) : Option FramedCurve := do
  let updated := if width = 0 then storage else copyCurveDescriptor width fields storage
  let descriptorFields := if width = 0 then fields else (updated.take (1 + fields.length)).drop 1
  let (after, arg) ← Curves.load provider width descriptorFields {machine with work := state.work}
  pure ⟨pos, {state with work := after.work}, after, arg, updated⟩

def loadFramedCurve (provider : Curves.Provider) (tariff : Nat → Option FrameTariff)
    (program : Bytes) (frameWidth limit : Nat) (pos : ScanPosition) (state : ReadMeter)
    (machine : Machine) (storage : Bytes) : Option FramedCurve := do
  let ((width, fields), next, ready) ← curveOperandRead.framed tariff program frameWidth limit false pos state
  applyCurve provider machine width fields storage next ready

/-- A failed operand or refill prevents installation. The handler applies
the flat handler's debit and passes its descriptor bytes to the provider,
retaining the descriptor in the machine for later instructions. -/
theorem load_framed_curve_trace (provider : Curves.Provider) (ctx : Context)
    (faithful : Curves.Implements provider ctx) (tariff : Nat → Option FrameTariff)
    (program : Bytes) (frameWidth limit : Nat) (pos : ScanPosition) (state : ReadMeter)
    (machine : Machine) (storage : Bytes) (minimum : 520 ≤ frameWidth) (inside : pos.pos ≤ limit)
    (bound : limit ≤ program.length) :
    loadFramedCurve provider tariff program frameWidth limit pos state machine storage = (do
      let ((width, fields), next, events) ← curveOperandRead.trace program frameWidth limit false pos
      let loaded ← runMeter tariff events state
      let after ← loadDomain {machine with work := loaded.work} (width :: fields)
      let updated := if width = 0 then storage else copyCurveDescriptor width fields storage
      pure ⟨next, {loaded with work := after.work}, after, Curves.curveArg after.curve, updated⟩) := by
  unfold loadFramedCurve
  rw [ScanRead.framed_eq_trace tariff program frameWidth limit false curveOperandRead pos state
    minimum bound inside]
  cases curveOperandRead.trace program frameWidth limit false pos with
  | none => rfl
  | some value =>
    obtain ⟨⟨width, fields⟩, next, events⟩ := value
    simp only [Bind.bind, Option.bind_some]
    cases runMeter tariff events state with
    | none => rfl
    | some loaded =>
      simp only [Option.bind_some, pure, applyCurve]
      have descriptor :
          (if width = 0 then fields else
            ((if width = 0 then storage else copyCurveDescriptor width fields storage).take
              (1 + fields.length)).drop 1) = fields := by
        by_cases named : width = 0
        · simp [named]
        · simp only [if_neg named, copyCurveDescriptor, Nat.add_comm 1, List.take_succ_cons,
            List.take_left, List.drop_succ_cons, List.drop_zero]
      rw [descriptor, Curves.load_eq provider ctx faithful]
      cases loadDomain {machine with work := loaded.work} (width :: fields) <;> rfl

end RegScript.CSource.Lookback
