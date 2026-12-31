import RegScript.CSourceLZ4Pull
import RegScript.CSourceCharge
import RegScript.CSourceFrontend

namespace RegScript.CSource.Lookback

open LZ4Block (Bytes)

private abbrev ExperimentalSources :=
  (String × String × String × (String × String × String)) ×
    (String × String) × (String × String × String) × (String × String × String) × (String × String)

/-- Prepare the same patched tree used by the replay, then expose its
translation units to a source check. -/
def withExperimentalInterpreter (file : String) (use : System.FilePath → IO α) : IO α := do
  let root := (← IO.FS.realPath file).parent.get!.parent.get!.parent.get!
  let study := root / "studies" / "stark"
  IO.FS.withTempDir fun staged => do
    let stage := "from pathlib import Path\nimport sys\nfrom wide_replay import stage_interpreter\n" ++
      "stage_interpreter(Path.cwd(), Path(sys.argv[1]), repeat_mode='wide', compressed=True, lookback=True)"
    let process ← IO.Process.output {
      cmd := "python3"
      cwd := study
      args := #["-B", "-c", stage, staged.toString]
    }
    unless process.exitCode == 0 do
      throw <| IO.userError s!"Experimental verifier staging failed: {process.stderr}"
    use (staged / "interpreter")

private def indexSources (file : String) : IO ExperimentalSources :=
  withExperimentalInterpreter file fun interpreter => do
    let unit := (interpreter / "verify.c").toString
    let read name := clangDefinition name file unit #["-D_FORTIFY_SOURCE=0"]
    let memory := (interpreter / "memory.c").toString
    let readMemory name := clangDefinition name file memory #["-D_FORTIFY_SOURCE=0"]
    return ((← read "lookback_u32", ← read "lookback_index", ← read "lookback_load",
      (← read "lookback_debit", ← read "debit", ← read "units")),
      (← read "rs_code_read", ← read "lookback_through"),
      (← read "Frame", ← read "enter_repeat", ← read "next_repeat"),
      (← read "walk_layout", ← read "walk_lookback", ← read "rs_verify_lookback"),
      (← readMemory "rs_take", ← readMemory "rs_byte"))

local elab "lookbackIndexSources!" : term => do
  let declarations ← indexSources (← Lean.getFileName)
  return Lean.toExpr declarations

private def declarations : ExperimentalSources := lookbackIndexSources!

private def source := declarations.1

def readSource := declarations.2.1.1

def throughSource := declarations.2.1.2

def repeatSources := declarations.2.2.1

def passSources := declarations.2.2.2.1

def operandReaderSources := declarations.2.2.2.2

/-- Check the full functions in the same patched translation unit as the
experimental replay. The proofs below model the index's successful path
and rejection, with backed spans and a resident cache. -/
theorem index_source :
    (source.1, source.2.1) = (r#"static uint32_t lookback_u32(const uint8_t *p) {
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}"#, r#"static _Bool lookback_index(RsCodeSource *code, size_t capacity) {
    if (code->input.len < 5)
        return 0;
    code->length = lookback_u32(code->input.data);
    code->shift = code->input.data[4];
    if (code->length > RS_LZ4_PROGRAM_LIMIT || code->shift < RS_LOOKBACK_MIN_SHIFT || code->shift > RS_LOOKBACK_MAX_SHIFT)
        return 0;
    const uint32_t bytes = 1U << code->shift;
    if (!code->cache || capacity < bytes)
        return 0;
    code->frames = (code->length + bytes - 1) >> code->shift;
    size_t pos = 5;
    for (uint32_t i = 0; i < code->frames; ++i) {
        if (!lookback_debit(code, 1) || code->input.len - pos < 4)
            return 0;
        code->offsets[i] = (uint32_t)pos;
        const uint32_t word = lookback_u32(code->input.data + pos);
        pos += 4;
        const uint32_t payload = word & ~LOOKBACK_RAW;
        const uint32_t left = code->length - (i << code->shift);
        const uint32_t expected = left < bytes ? left : bytes;
        if (!payload || payload > code->input.len - pos || ((word & LOOKBACK_RAW) && payload != expected))
            return 0;
        pos += payload;
    }
    return pos == code->input.len;
}"#) := rfl

theorem refill_source :
    source.2.2.1 = r#"static _Bool lookback_load(RsCodeSource *code, uint32_t index) {
    if (index == code->resident_index)
        return 1;
    if (index >= code->frames)
        return 0;
    const uint8_t *record = code->input.data + code->offsets[index];
    const uint32_t word = lookback_u32(record);
    const RsSpan payload = {record + 4, word & ~LOOKBACK_RAW};
    if (word & LOOKBACK_RAW) {
        code->resident = payload;
    } else {
        const uint32_t left = code->length - (index << code->shift);
        const uint32_t capacity = 1U << code->shift;
        const uint32_t size = left < capacity ? left : capacity;
        if (!lookback_debit(code, units(payload.len, 8) + units(size, 8)))
            return 0;
        RsLz4Decoder decoder;
        if (!rs_lz4_begin(&decoder, payload, size, code->cache, capacity, code->machine->result.remaining))
            return 0;
        RsSpan part;
        if (!rs_lz4_pull(&decoder, size, &part) || decoder.phase != RS_LZ4_DONE || !lookback_debit(code, decoder.sequences))
            return 0;
        code->resident = part;
        ++code->stats.decodes;
        code->stats.decoded_bytes += size;
    }
    code->resident_index = index;
    return 1;
}"# := rfl

theorem refill_meter_source :
    source.2.2.2 = (r#"static _Bool lookback_debit(RsCodeSource *code, size_t amount) {
    if (!debit(code->machine, amount))
        return 0;
    code->stats.work += (uint32_t)amount;
    return 1;
}"#, r#"static inline _Bool debit(Machine *m, size_t n) {
    if (n > m->result.remaining)
        return 0;
    m->result.remaining -= (uint32_t)n;
    m->result.spent += (uint32_t)n;
    return 1;
}"#, r#"static inline size_t units(size_t n, size_t width) {
    return (n + width - 1) / width;
}"#) := rfl

private def word (a b c d : UInt8) : Nat :=
  a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat

private def cWord (a b c d : UInt8) : UInt32 :=
  a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)

theorem cWord_refines (a b c d : UInt8) : (cWord a b c d).toNat = word a b c d := by
  have append (k lo hi : Nat) (fits : lo < 2^k) (room : 2^k * hi < 2^32) :
      lo ||| ((hi <<< k) % 2^32) = lo + 2^k * hi := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt room, Nat.or_comm,
      ← Nat.two_pow_add_eq_or_of_lt fits, Nat.add_comm]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  simp only [cWord, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
    UInt32.reduceToNat, Nat.reduceMod]
  rw [append 8 _ _ ha (by omega), append 16 _ _ (by omega) (by omega),
    append 24 _ _ (by omega) (by omega)]
  rfl

theorem cPayloadSize_refines (packed : UInt32) :
    (packed &&& ~~~(0x80000000 : UInt32)).toNat = packed.toNat % 2^31 := by
  rw [UInt32.toNat_and]
  change packed.toNat &&& (2^31 - 1) = _
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem cRawFlag_refines (packed : UInt32) :
    (packed &&& 0x80000000 ≠ 0) ↔ 2^31 ≤ packed.toNat := by
  rw [ne_eq, ← UInt32.toNat_inj, UInt32.toNat_and]
  change (packed.toNat &&& 2^31) ≠ 0 ↔ _
  have low : (packed.toNat &&& 2^31) % 2^31 = 0 := by
    rw [Nat.and_mod_two_pow, Nat.mod_self, Nat.and_zero]
  have high : (packed.toNat &&& 2^31) / 2^31 = packed.toNat / 2^31 % 2 := by
    rw [Nat.and_div_two_pow, Nat.div_self (by decide), Nat.and_comm, Nat.one_and_eq_mod_two]
  have := packed.toNat_lt
  omega

def frameCount (length width : Nat) : Nat := (length + width - 1) / width

structure FrameRecord where
  offset : Nat
  payload : Bytes
  raw : Bool
  deriving Repr

/-- The structural index consumes the records and rejects trailing bytes.
Offsets are relative to the envelope after its opcode. -/
def records (width length : Nat) : Nat → Nat → Bytes → Option (List FrameRecord)
  | 0, _, [] => some []
  | n + 1, pos, a :: b :: c :: d :: tail => do
    let payloadSize := word a b c d % 2^31
    let raw := decide (2^31 ≤ word a b c d)
    let expected := min width length
    if payloadSize = 0 ∨ tail.length < payloadSize ∨ (raw = true ∧ payloadSize ≠ expected) then
      none
    else
      let rest ← records width (length - width) n (pos + 4 + payloadSize) (tail.drop payloadSize)
      pure (⟨pos, tail.take payloadSize, raw⟩ :: rest)
  | _, _, _ => none

/-- The index loop's remaining budget and current byte position. A failure
discards the partial index. The returned budget is the one visible to the
next stage when indexing succeeds. -/
def meteredRecords (width length : Nat) :
    Nat → Nat → Nat → Bytes → Option (List FrameRecord × Nat)
  | 0, _, work, [] => some ([], work)
  | n + 1, pos, work + 1, a :: b :: c :: d :: tail => do
    let payloadSize := word a b c d % 2^31
    let raw := decide (2^31 ≤ word a b c d)
    if payloadSize = 0 ∨ tail.length < payloadSize ∨ (raw = true ∧ payloadSize ≠ min width length) then
      none
    else
      let (rest, remaining) ←
        meteredRecords width (length - width) n (pos + 4 + payloadSize) work (tail.drop payloadSize)
      pure (⟨pos, tail.take payloadSize, raw⟩ :: rest, remaining)
  | _, _, _, _ => none

theorem meteredRecords_eq (width length n pos work : Nat) (wire : Bytes) :
    meteredRecords width length n pos work wire =
      if n ≤ work then (records width length n pos wire).map (·, work - n) else none := by
  induction n generalizing length pos work wire with
  | zero => cases wire <;> simp [meteredRecords, records]
  | succ n ih =>
    cases work with
    | zero => cases wire <;> simp [meteredRecords]
    | succ work =>
      cases wire with
      | nil => simp [meteredRecords, records]
      | cons a wire =>
        cases wire with
        | nil => simp [meteredRecords, records]
        | cons b wire =>
          cases wire with
          | nil => simp [meteredRecords, records]
          | cons c wire =>
            cases wire with
            | nil => simp [meteredRecords, records]
            | cons d tail =>
              simp only [meteredRecords, records, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
              by_cases fits : n ≤ work
              · simp only [fits, if_true]
                split
                · rfl
                · rw [ih, if_pos fits]
                  cases records width (length - width) n (pos + 4 + word a b c d % 2^31)
                    (tail.drop (word a b c d % 2^31)) <;> rfl
              · simp only [fits, if_false]
                split <;> simp [ih, fits]

/-- Every accepted record points to a complete, nonempty payload in the
original interval. -/
theorem records_bounds (width length n pos : Nat) (wire : Bytes) (fs : List FrameRecord)
    (ok : records width length n pos wire = some fs) :
    fs.length = n ∧
      ∀ f ∈ fs, pos ≤ f.offset ∧ 0 < f.payload.length ∧
        f.offset + 4 + f.payload.length ≤ pos + wire.length ∧
        (wire.drop (f.offset - pos + 4)).take f.payload.length = f.payload := by
  induction n generalizing length pos wire fs with
  | zero =>
    cases wire <;> simp_all [records]
  | succ n ih =>
    match wire with
    | a :: b :: c :: d :: tail =>
      simp only [records] at ok
      split at ok
      · contradiction
      · rename_i valid
        let size := word a b c d % 2^31
        cases hrest : records width (length - width) n (pos + 4 + size) (tail.drop size) with
        | none => simp [size, hrest] at ok
        | some rest =>
          change (records width (length - width) n (pos + 4 + size) (tail.drop size) >>= _) = some fs at ok
          rw [hrest] at ok
          change some (_ :: rest) = some fs at ok
          cases ok
          obtain ⟨count, bounds⟩ := ih _ _ _ _ hrest
          have fits : size ≤ tail.length := by
            apply Nat.le_of_not_gt
            intro h
            exact valid (Or.inr (Or.inl h))
          have nonempty : 0 < size := by
            apply Nat.pos_of_ne_zero
            intro h
            exact valid (Or.inl h)
          simp only [List.length_cons, count, true_and, List.mem_cons]
          intro f h
          rcases h with rfl | member
          · refine ⟨Nat.le_refl _, ?_, ?_, ?_⟩
            · change 0 < (tail.take size).length
              simpa only [List.length_take, Nat.min_eq_left fits] using nonempty
            · change pos + 4 + (tail.take size).length ≤
                pos + (a :: b :: c :: d :: tail).length
              simp only [List.length_take, Nat.min_eq_left fits, List.length_cons]
              omega
            · change ((a :: b :: c :: d :: tail).drop (pos - pos + 4)).take
                (tail.take size).length = tail.take size
              simp [Nat.min_eq_left fits]
          · obtain ⟨start, nonzero, finish, payload⟩ := bounds f member
            simp only [List.length_drop] at finish
            refine ⟨by omega, nonzero, by omega, ?_⟩
            rw [List.drop_drop] at payload
            have offset : f.offset - pos + 4 = 4 + (size + (f.offset - (pos + 4 + size) + 4)) := by
              omega
            rw [offset, ← List.drop_drop]
            exact payload
    | [] | [_] | [_, _] | [_, _, _] => simp [records] at ok

theorem frameCount_bounds (length shift : Nat) (size : length ≤ 4000000)
    (lo : 14 ≤ shift) (hi : shift ≤ 16) :
    frameCount length (2^shift) ≤ 245 ∧ length + 2^shift - 1 < 2^32 := by
  have shifts : shift = 14 ∨ shift = 15 ∨ shift = 16 := by omega
  rcases shifts with rfl | rfl | rfl <;> simp [frameCount] <;> omega

theorem cFrameCount_refines (length shift : UInt32) (size : length.toNat ≤ 4000000)
    (lo : 14 ≤ shift.toNat) (hi : shift.toNat ≤ 16) :
    ((length + ((1 : UInt32) <<< shift) - 1) >>> shift).toNat =
      frameCount length.toNat (2^shift.toNat) := by
  have shifts : shift = 14 ∨ shift = 15 ∨ shift = 16 := by
    simp only [← UInt32.toNat_inj, UInt32.reduceToNat]
    omega
  have width : (((1 : UInt32) <<< shift)).toNat = 2^shift.toNat := by
    rcases shifts with rfl | rfl | rfl <;> decide
  have widthBounds : 1 ≤ 2^shift.toNat ∧ 2^shift.toNat ≤ 65536 := by
    rcases shifts with rfl | rfl | rfl <;> decide
  have sum : (length + ((1 : UInt32) <<< shift)).toNat = length.toNat + 2^shift.toNat := by
    rw [UInt32.toNat_add, width, Nat.mod_eq_of_lt (by omega)]
  have one : (1 : UInt32) ≤ length + ((1 : UInt32) <<< shift) := by
    rw [UInt32.le_iff_toNat_le, sum]
    exact Nat.le_trans widthBounds.1 (Nat.le_add_left _ _)
  rw [UInt32.toNat_shiftRight, UInt32.toNat_sub_of_le _ _ one, sum,
    Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  rfl

/-- The header and work checks at the frame-index boundary. The opcode
has already been removed and `capacity` is the size of the backed cache. -/
def index (wire : Bytes) (capacity work : Nat) : Option (List FrameRecord × Nat) :=
  match wire with
  | a :: b :: c :: d :: s :: tail =>
    let length := word a b c d
    let shift := s.toNat
    let width := 2^shift
    if length > 4000000 ∨ shift < 14 ∨ 16 < shift then none
    else if capacity < width then none
    else meteredRecords width length (frameCount length width) 5 work tail
  | _ => none

/-- Decoded length and frame shift in the compression envelope. An index
is published only if both fields are in range and all records fit. -/
def envelopeGeometry : Bytes → Option (Nat × Nat)
  | a :: b :: c :: d :: shift :: _ => some (word a b c d, shift.toNat)
  | _ => none

theorem index_geometry (wire : Bytes) (capacity work : Nat) (frames : List FrameRecord)
    (remaining : Nat) (indexed : index wire capacity work = some (frames, remaining)) :
    ∃ length shift, envelopeGeometry wire = some (length, shift) ∧
      length ≤ 4000000 ∧ 14 ≤ shift ∧ shift ≤ 16 ∧ 2^shift ≤ capacity ∧
      frames.length = frameCount length (2^shift) := by
  match wire with
  | a :: b :: c :: d :: shift :: tail =>
    let length := word a b c d
    let exponent := shift.toNat
    let width := 2^exponent
    change (if length > 4000000 ∨ exponent < 14 ∨ 16 < exponent then none
      else if capacity < width then none
      else meteredRecords width length (frameCount length width) 5 work tail) =
        some (frames, remaining) at indexed
    split at indexed
    · contradiction
    · rename_i geometry
      split at indexed
      · contradiction
      · rename_i cache
        refine ⟨length, exponent, rfl, by omega, by omega, by omega, by omega, ?_⟩
        rw [meteredRecords_eq] at indexed
        split at indexed
        · cases parsed : records width length (frameCount length width) 5 tail with
          | none => simp [parsed] at indexed
          | some fs =>
            simp only [parsed, Option.map_some, Option.some.injEq, Prod.mk.injEq] at indexed
            exact indexed.1 ▸ (records_bounds _ _ _ _ _ _ parsed).1
        · contradiction
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp [index] at indexed

/-- An admitted index fits the fixed offset array, charges exactly one
unit per record, and each indexed payload is backed by the wire bytes.
The admitted witness size ensures each offset fits its C uint32_t slot. -/
theorem index_admitted (wire : Bytes) (capacity work : Nat) (fs : List FrameRecord)
    (remaining : Nat) (admitted : wire.length ≤ 4000000)
    (ok : index wire capacity work = some (fs, remaining)) :
    fs.length ≤ 245 ∧ remaining + fs.length = work ∧
      ∀ f ∈ fs, 5 ≤ f.offset ∧ f.offset < 2^32 ∧ 0 < f.payload.length ∧
        f.offset + 4 + f.payload.length ≤ wire.length ∧
        (wire.drop (f.offset + 4)).take f.payload.length = f.payload := by
  match wire with
  | a :: b :: c :: d :: s :: tail =>
    let length := word a b c d
    let shift := s.toNat
    let width := 2^shift
    let n := frameCount length width
    change (if length > 4000000 ∨ shift < 14 ∨ 16 < shift then none
      else if capacity < width then none else meteredRecords width length n 5 work tail) =
      some (fs, remaining) at ok
    split at ok
    · contradiction
    · rename_i header
      split at ok
      · contradiction
      · have bounded : n ≤ 245 := (frameCount_bounds length shift
          (by omega) (by omega) (by omega)).1
        rw [meteredRecords_eq] at ok
        split at ok
        · rename_i paid
          cases hr : records width length n 5 tail with
          | none => simp [hr] at ok
          | some frames =>
            simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ok
            obtain ⟨rfl, rfl⟩ := ok
            obtain ⟨count, bounds⟩ := records_bounds _ _ _ _ _ _ hr
            refine ⟨count ▸ bounded, by omega, ?_⟩
            intro f member
            obtain ⟨start, nonempty, finish, payload⟩ := bounds f member
            simp only [List.length_cons] at admitted ⊢
            refine ⟨start, by omega, nonempty, by omega, ?_⟩
            have offset : f.offset + 4 = 5 + (f.offset - 5 + 4) := by omega
            rw [offset, ← List.drop_drop]
            exact payload
        · contradiction
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp [index] at ok

/-- Arguments used on a compressed cache miss once its byte debit succeeds.
The residual work is the block decoder's sequence limit. -/
def refillArgs (shift : Nat) (size limit : UInt32) (f : FrameRecord) : LZ4.BeginArgs :=
  ⟨true, true, f.payload.length, true, (2^shift : Nat).toUInt32, size, limit⟩

private theorem refill_admitted (f : FrameRecord) (nonempty : 0 < f.payload.length)
    (shift : Nat) (lo : 14 ≤ shift) (hi : shift ≤ 16) (size sequenceLimit : UInt32)
    (bounded : size.toNat ≤ 2^shift) :
    (LZ4.begin (refillArgs shift size sequenceLimit f)).1 = true ∧
      (refillArgs shift size sequenceLimit f).capacity.toNat = 2^shift := by
  let a := refillArgs shift size sequenceLimit f
  have shifts : shift = 14 ∨ shift = 15 ∨ shift = 16 := by omega
  have maxWidth : 2^shift ≤ 65536 := by
    rcases shifts with rfl | rfl | rfl <;> decide
  have sizeLimit : ¬size > 4000000 := by
    change ¬(4000000 : UInt32) < size
    rw [UInt32.lt_iff_toNat_lt]
    change ¬4000000 < size.toNat
    omega
  let width := (2^shift : Nat).toUInt32
  have widthFloor : ¬width < 16384 := by
    dsimp [width]
    rcases shifts with rfl | rfl | rfl <;> decide
  have widthMask : (width &&& (width - 1) == 0) = true := by
    dsimp [width]
    rcases shifts with rfl | rfl | rfl <;> decide
  refine ⟨(LZ4.begin_success_iff a).2
      ⟨rfl, rfl, Nat.ne_of_gt nonempty, rfl, widthFloor, widthMask, sizeLimit⟩, ?_⟩
  change width.toNat = 2^shift
  exact UInt32.toNat_ofNat_of_lt' (by change 2^shift < 2^32; omega)

/-- The index supplies the exact backed input span to the block refinement.
This covers each indexed compressed payload, including malformed blocks.
The caller still has to relate the cache, work debit and returned phase
of the one-shot refill to the walker. -/
theorem indexed_decoder_refines (wire : Bytes) (capacity work remaining : Nat)
    (fs : List FrameRecord) (admittedWire : wire.length ≤ 4000000)
    (indexed : index wire capacity work = some (fs, remaining))
    (f : FrameRecord) (member : f ∈ fs) (shift : Nat)
    (lo : 14 ≤ shift) (hi : shift ≤ 16) (size sequenceLimit : UInt32)
    (bounded : size.toNat ≤ 2^shift) (limit : LZ4Block.Incremental.State → UInt32)
    (positive : ∀ s, 0 < (limit s).toNat) (memory : LZ4.Ring.Memory) :
    ∃ out, LZ4.BlockCalls (refillArgs shift size sequenceLimit f).capacity.toNat limit
      (LZ4Block.Incremental.start ((wire.drop (f.offset + 4)).take f.payload.length)
        size.toNat sequenceLimit.toNat) memory out ∧
      out = LZ4Block.decode f.payload size.toNat sequenceLimit.toNat := by
  obtain ⟨_, _, bounds⟩ := index_admitted wire capacity work fs remaining admittedWire indexed
  obtain ⟨_, _, nonempty, _, payload⟩ := bounds f member
  have accept := (refill_admitted f nonempty shift lo hi size sequenceLimit bounded).1
  rw [payload]
  exact LZ4.decode_refines _ f.payload accept limit positive memory

def refillByteWork (compressed decoded : Nat) : Nat :=
  (compressed + 7) / 8 + (decoded + 7) / 8

theorem refillByteWork_eq (abi : Charge.SizeABI) (compressed decoded : Nat)
    (inputFits : compressed ≤ 4000000) (outputFits : decoded ≤ 4000000) :
    Charge.spanUnits abi compressed 8 + Charge.spanUnits abi decoded 8 =
      refillByteWork compressed decoded := by
  rw [Charge.spanUnits_eq_bounded abi compressed inputFits,
    Charge.spanUnits_eq_bounded abi decoded outputFits]
  rfl

theorem unfunded_refill (compressed decoded : Nat) (meter : Charge.Work)
    (unfunded : meter.remaining.toNat < refillByteWork compressed decoded) :
    Charge.debit (refillByteWork compressed decoded) meter = some (false, meter) := by
  rw [Charge.debit_eq, if_pos unfunded]

/-- The auxiliary work statistic cannot wrap while the main meter is
funded and already counts all prior lookback work. -/
theorem refill_stat (meter : Charge.Work) (stat : UInt32) (amount : Nat)
    (budget : meter.spent.toNat + meter.remaining.toNat < 2^32)
    (covered : stat.toNat ≤ meter.spent.toNat) (funded : amount ≤ meter.remaining.toNat) :
    (stat + amount.toUInt32).toNat = stat.toNat + amount := by
  have fits : amount < 2^32 := by omega
  rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' fits, Nat.mod_eq_of_lt (by omega)]

/-- A funded compressed miss first debits both byte charges, passes the
remaining budget to the one-shot decoder, and can debit the exact sequence
count after a successful pull. The cache then holds the decoded bytes. -/
theorem funded_refill (wire : Bytes) (capacity work remaining : Nat)
    (fs : List FrameRecord) (admittedWire : wire.length ≤ 4000000)
    (indexed : index wire capacity work = some (fs, remaining))
    (f : FrameRecord) (member : f ∈ fs) (shift : Nat)
    (lo : 14 ≤ shift) (hi : shift ≤ 16) (size : UInt32)
    (positive : 0 < size.toNat) (bounded : size.toNat ≤ 2^shift)
    (meter : Charge.Work) (budget : meter.spent.toNat + meter.remaining.toNat < 2^32)
    (funded : refillByteWork f.payload.length size.toNat ≤ meter.remaining.toNat)
    (memory : LZ4.Ring.Memory) :
    let byteWork := refillByteWork f.payload.length size.toNat
    ∃ byteMeter result, Charge.debit byteWork meter = some (true, byteMeter) ∧
      byteMeter.remaining.toNat = meter.remaining.toNat - byteWork ∧
      LZ4.Calls (2^shift) size.toNat
        (LZ4Block.Incremental.start ((wire.drop (f.offset + 4)).take f.payload.length)
          size.toNat byteMeter.remaining.toNat) memory result ∧
      result.map (fun p => p.1.history.reverse) =
        LZ4Block.decode f.payload size.toNat byteMeter.remaining.toNat ∧
      ∀ t final, result = some (t, final) →
        t.phase = .done ∧ t.history.length = size.toNat ∧
        (∀ j < size.toNat, final j = t.history.reverse[j]?) ∧
        ∃ next, Charge.debit (byteMeter.remaining.toNat - t.fuel) byteMeter =
          some (true, next) ∧
          next.spent.toNat = meter.spent.toNat + byteWork + (byteMeter.remaining.toNat - t.fuel) ∧
          next.remaining.toNat = t.fuel := by
  dsimp only
  obtain ⟨_, _, bounds⟩ := index_admitted wire capacity work fs remaining admittedWire indexed
  obtain ⟨_, _, nonempty, _, payload⟩ := bounds f member
  let fee := refillByteWork f.payload.length size.toNat
  obtain ⟨bytes, paid, spent, left⟩ := Charge.debit_accounting meter fee budget funded
  let a := refillArgs shift size bytes.remaining f
  obtain ⟨accept, width⟩ := refill_admitted f nonempty shift lo hi size bytes.remaining bounded
  have fit : a.size.toNat ≤ a.capacity.toNat := by
    change size.toNat ≤ (refillArgs shift size bytes.remaining f).capacity.toNat
    rwa [width]
  obtain ⟨out, pulls, decode, done⟩ := LZ4.full_pull_refines a f.payload accept positive fit memory
  change LZ4.Calls (refillArgs shift size bytes.remaining f).capacity.toNat size.toNat
    (LZ4Block.Incremental.start f.payload size.toNat bytes.remaining.toNat) memory out at pulls
  rw [width, ← payload] at pulls
  refine ⟨bytes, out, paid, left, pulls, decode, ?_⟩
  intro t final returned
  obtain ⟨finished, length, counted, cache⟩ := done t final returned
  have limit : t.fuel ≤ bytes.remaining.toNat := counted.1
  have budget' : bytes.spent.toNat + bytes.remaining.toNat < 2^32 := by omega
  obtain ⟨next, paidSeq, total, leftSeq⟩ := Charge.debit_accounting bytes
    (bytes.remaining.toNat - t.fuel) budget' (by omega)
  exact ⟨finished, length, cache, next, paidSeq, by omega, by omega⟩

/-- If two adjacent decoded spans are available, the split copy returns
the same bytes as a contiguous read. The copies fit the 520-byte scratch
buffer whenever the requested operand does. -/
theorem split_read (first next : Bytes) (offset length : Nat)
    (inside : offset ≤ first.length) (crosses : first.length - offset < length)
    (fits : offset + length ≤ first.length + next.length) (operand : length ≤ 520) :
    (first.drop offset ++ next.take (length - (first.length - offset))) =
      ((first ++ next).drop offset).take length ∧
    (first.drop offset).length + (next.take (length - (first.length - offset))).length =
      length ∧ length ≤ 520 := by
  have firstPart : (first.drop offset).length ≤ length := by
    simp only [List.length_drop]
    omega
  have secondPart : length - (first.length - offset) ≤ next.length := by omega
  refine ⟨?_, ?_, operand⟩
  · rw [List.drop_append_of_le_length inside, List.take_append,
      List.take_of_length_le firstPart, List.length_drop]
  · simp only [List.length_drop, List.length_take, Nat.min_eq_left secondPart]
    omega

end RegScript.CSource.Lookback
