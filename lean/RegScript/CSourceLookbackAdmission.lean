import RegScript.CSourceAdmission
import RegScript.CSourceLookbackScan

namespace RegScript.CSource.Lookback

open Host Native

private def indexedVerifierDeclarations (file : String) : IO (String × String × List String × List String) :=
  withExperimentalInterpreter file fun interpreter => do
    let flags := #["-D_FORTIFY_SOURCE=0"]
    let read name := clangDefinition name file (interpreter / "verify.c").toString flags
    let (select, entry, core) ← (do
      pure (← read "is_framed", ← read "rs_verify", ← read "verify_with_cache"))
    let base ← clangDefinition "rs_verify" file "verify.c" flags
    return (select, entry, core.splitOn "\n", base.splitOn "\n")

local elab "indexedVerifierSources!" : term => do
  let declarations ← indexedVerifierDeclarations (← Lean.getFileName)
  return Lean.toExpr declarations

private def indexedVerifierSources : String × String × List String × List String := indexedVerifierSources!

theorem indexed_selector_source : indexedVerifierSources.1 =
    r#"static _Bool is_framed(RsSpan program, RsSpan control) {
    return control.len && control.data && control.data[0] == (RS_REGISTER_LEAF | 1) && program.len && program.data && program.data[0] == RS_OP_DECOMPRESS;
}"# := rfl

theorem indexed_wrapper_source : indexedVerifierSources.2.1 =
    r#"_Bool rs_verify(RsWorkspace *w, const RsVerifier *v, const RsSpan *items, size_t count, RsResult *result) {
    if (items && (count == 3 || count == 4) && is_framed(items[1], items[2])) {
        uint8_t cache[65536];
        return rs_verify_lookback(w, v, items, count, result, cache, sizeof (cache), ((void *)0));
    }
    return verify_with_cache(w, v, items, count, result, ((void *)0), 0, ((void *)0), 0);
}"# := rfl

/-- The indexed verifier reuses base funding and the witness item and
annex handling. Its additional gate selects the framed leaf before the
authentication callback, which sees the original encoded program. -/
theorem indexed_funding_source : (indexedVerifierSources.2.2.1.drop 3).take 21 =
    (indexedVerifierSources.2.2.2.drop 1).take 21 := rfl

theorem indexed_admission_source : (indexedVerifierSources.2.2.1.drop 24).take 5 = [
    "    if (control.len > 1 + 128 * 32 || control.len % 32 != 1)",
    "        return 0;",
    "    const _Bool register_version = control.data[0] == (RS_REGISTER_LEAF | 1);",
    "    if ((!register_version && control.data[0] != 237) || is_framed(program, control) != indexed || !v->authenticate(v->user, program, control, annex))",
    "        return 0;"] := rfl

theorem indexed_call_source : (indexedVerifierSources.2.2.1.drop 30).take 10 = [
    "    m.result.remaining = 656U + 4U * (uint32_t)physical;",
    "    if (indexed) {",
    "        RsSpan payload = {program.data + 1, program.len - 1};",
    "        _Bool valid = walk_lookback(&m, payload, cache, capacity, stats);",
    "        if (!rs_workspace_finish(w) || !valid)",
    "            return 0;",
    "        if (result)",
    "            *result = m.result;",
    "        return 1;",
    "    }"] := rfl

private def framedAuth (authenticate : Admission.Args → Option VM.Context) (args : Admission.Args) :
    Option VM.Context := if args.program.head? = some 0xf4 then authenticate args else none

structure IndexedInput where
  context : VM.Context
  stream : Bytes
  payload : Bytes
  budget : Nat

/-- The `indexed` path retains the physical encoded item's contribution
to funding. Only the index call advances past the leading marker. -/
def prepareIndexed (bits : Nat) (present : Bytes → Bool) (authenticate : Admission.Args → Option VM.Context)
    (items : List Bytes) : Option IndexedInput :=
  (Admission.prepareCall bits present (framedAuth authenticate) items).map fun (physical, ctx) =>
    ⟨ctx, items[0]?.getD [], (items[1]?.getD []).drop 1, (workBudget32 physical.toUInt32).toNat⟩

/-- All witness sizes, path depths and annex checks are those of base
admission, with the frame marker required before authentication. The
index receives the exact suffix and the witness-backed work credit. -/
theorem prepare_indexed_eq (bits : Nat) (abi : bits = 32 ∨ bits = 64) (present : Bytes → Bool)
    (authenticate : Admission.Args → Option VM.Context) (items : List Bytes)
    (live : ∀ bytes ∈ items, bytes.length ≠ 0 → present bytes = true) :
    prepareIndexed bits present authenticate items =
      (admitEnvelope (fun e => framedAuth authenticate (Admission.Args.ofEnvelope e)) items).map
        fun (e, ctx) => ⟨ctx, e.stream, e.program.drop 1, workBudget (witnessSize items)⟩ := by
  unfold prepareIndexed
  rw [Admission.prepareCall_eq bits abi _ items present live]
  cases admitted : admitEnvelope (fun e => framedAuth authenticate (Admission.Args.ofEnvelope e)) items with
  | none => rfl
  | some result =>
    obtain ⟨e, ctx⟩ := result
    have kept := admitted
    simp only [admitEnvelope, bind, guard, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at kept
    obtain ⟨_, funded, en, envelope, _, _, c, _, same⟩ := kept
    cases same
    have itemsEqual := envelope_eq_some.mp envelope
    have cap : witnessSize items ≤ 4000000 := by
      by_cases fundedSize : witnessSize items ≤ 4000000
      · exact fundedSize
      · simp [fundedSize, failure] at funded
    have entryBytes : items[0]?.getD [] = e.stream ∧ items[1]?.getD [] = e.program := by
      rw [itemsEqual]
      rcases e with ⟨s, p, path, _ | _⟩ <;> exact ⟨rfl, rfl⟩
    simp only [Option.map_some, entryBytes.1, entryBytes.2, workBudget32_nat _ cap]

/-- Compose index admission with the complete structural pass. The
decoded view and refill tariff describe the indexed payloads. This
accounts for the index charge in the same meter that pays for the
structural sweep and any subsequent execution. -/
theorem indexed_scan_receipt (input : IndexedInput) (program : Bytes) (shift capacity : Nat)
    (tariff : Nat → Option FrameTariff) (frames : List FrameRecord) (remaining : Nat)
    (bounded : input.payload.length ≤ 4000000) (cleanup : Bool)
    (geometry : envelopeGeometry input.payload = some (program.length, shift))
    (indexed : index input.payload capacity input.budget = some (frames, remaining))
    (execute : ReadMeter → Option ReadMeter) :
    let width := 2^shift
    ∃ flat scanned,
      FlatScan program width (initialScan program) flat ∧
      FramedScan tariff program width (initialScan program) ⟨none, remaining⟩ scanned ∧
      receiptAfterPreflight input.budget cleanup execute
        (finishScan tariff frames.length scanned) =
      receiptAfterPreflight input.budget cleanup execute (do
        let (tag, _) ← flat
        let paid ← runMeter tariff (.vm frames.length :: frameEvents 0 frames.length) ⟨none, input.budget⟩
        pure (tag, paid)) := by
  obtain ⟨n, s, recorded, _, lower, upper, _, count⟩ :=
    index_geometry input.payload capacity input.budget frames remaining indexed
  rw [geometry] at recorded
  obtain ⟨lengthEq, shiftEq⟩ := Prod.mk.inj (Option.some.inj recorded)
  subst n; subst s
  have widthBound : 520 ≤ 2^shift := by
    have sizes : shift = 14 ∨ shift = 15 ∨ shift = 16 := by omega
    rcases sizes with rfl | rfl | rfl <;> decide
  have account := (index_admitted input.payload capacity input.budget frames remaining bounded indexed).2.1
  have funded : frames.length ≤ input.budget := by omega
  have indexDebit : runMeter tariff [.vm frames.length] ⟨none, input.budget⟩ = some ⟨none, remaining⟩ := by
    simp [runMeter, meter, eventCost, funded, Option.bind, show input.budget - frames.length = remaining by omega]
  obtain ⟨flat, scanned, parsed, metered, same⟩ := scan_receipt_projection tariff program (2^shift)
    ⟨none, remaining⟩ input.budget cleanup execute widthBound
  refine ⟨flat, scanned, parsed, metered, ?_⟩
  rw [count, same]
  rw [← count, show MeterEvent.vm frames.length :: frameEvents 0 frames.length =
    [.vm frames.length] ++ frameEvents 0 frames.length by rfl, runMeter_append, indexDebit]
  rfl

end RegScript.CSource.Lookback
