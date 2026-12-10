import RegScript.CSourceLZ4Pull
import RegScript.CSourceFrontend
import Std.Tactic.BVDecide

namespace RegScript.CSource.Lookback

open LZ4Block (Bytes)

private def indexSources (file : String) : IO (String × String) := do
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
    let unit := (staged / "interpreter" / "verify.c").toString
    let read ← clangDefinition "lookback_u32" file unit #["-D_FORTIFY_SOURCE=0"]
    let index ← clangDefinition "lookback_index" file unit #["-D_FORTIFY_SOURCE=0"]
    return (read, index)

local elab "lookbackIndexSources!" : term => do
  let (read, index) ← indexSources (← Lean.getFileName)
  return Lean.toExpr (read, index)

private def source : String × String := lookbackIndexSources!

/-- Check the full functions in the same patched translation unit as the
experimental replay. The proofs below model the index's successful path
and rejection, with backed spans and a resident cache. -/
theorem index_source :
    source = (r#"static uint32_t lookback_u32(const uint8_t *p) {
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

private def word (a b c d : UInt8) : Nat :=
  a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat

private def cWord (a b c d : UInt8) : UInt32 :=
  a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)

theorem cWord_refines (a b c d : UInt8) : (cWord a b c d).toNat = word a b c d := by
  have eq : cWord a b c d =
      a.toUInt32 + 256 * b.toUInt32 + 65536 * c.toUInt32 + 16777216 * d.toUInt32 := by
    unfold cWord
    bv_decide
  rw [eq]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  simp only [word, UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32, UInt32.reduceToNat]
  repeat first | rw [Nat.mod_eq_of_lt (by omega)]

theorem cPayloadSize_refines (packed : UInt32) :
    (packed &&& ~~~(0x80000000 : UInt32)).toNat = packed.toNat % 2^31 := by
  rw [UInt32.toNat_and]
  change packed.toNat &&& (2^31 - 1) = _
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem cRawFlag_refines (packed : UInt32) :
    (packed &&& 0x80000000 ≠ 0) ↔ 2^31 ≤ packed.toNat := by
  have flag : (packed &&& 0x80000000 ≠ 0) ↔ 0x80000000 ≤ packed := by
    bv_decide
  rw [flag, UInt32.le_iff_toNat_le]
  rfl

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
  have accept : (LZ4.begin {a with inputLength := f.payload.length}).1 = true := by
    apply (LZ4.begin_success_iff _).2
    exact ⟨rfl, rfl, Nat.ne_of_gt nonempty, rfl, widthFloor, widthMask, sizeLimit⟩
  rw [payload]
  exact LZ4.decode_refines a f.payload accept limit positive memory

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
