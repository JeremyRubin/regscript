import RegScript.CSourceLookbackIndex
import RegScript.CSourceWideRepeat

namespace RegScript.CSource.Lookback

open LZ4Block (Bytes)

theorem read_source :
    readSource = r#"_Bool rs_code_read(RsCodeSource *code, size_t pos, size_t length, RsSpan *out) {
    if (pos > code->length || length > code->length - pos)
        return 0;
    if (!length) {
        *out = (RsSpan){0};
        return 1;
    }
    const uint32_t index = (uint32_t)pos >> code->shift;
    if ((code->preflight && !lookback_through(code, index + 1)) || !lookback_load(code, index))
        return 0;
    const size_t offset = pos - (index << code->shift);
    const size_t first = code->resident.len - offset;
    if (length <= first) {
        *out = (RsSpan){code->resident.data + offset, length};
        return 1;
    }
    if (length > sizeof (code->spanning))
        return 0;
    memcpy(code->spanning, code->resident.data + offset, first);
    if ((code->preflight && !lookback_through(code, index + 2)) || !lookback_load(code, index + 1) || length - first > code->resident.len)
        return 0;
    memcpy(code->spanning + first, code->resident.data, length - first);
    *out = (RsSpan){code->spanning, length};
    return 1;
}"# := rfl

/-- The C shifts and subtraction recover the frame quotient and the
in-frame remainder without narrowing or overflow. -/
theorem reader_geometry (pos : Nat) (shift : UInt32)
    (fits : pos ≤ 4000000) (maxShift : shift.toNat ≤ 16) :
    let index := pos.toUInt32 >>> shift
    index.toNat = pos / 2^shift.toNat ∧ pos - (index <<< shift).toNat = pos % 2^shift.toNat := by
  let index := pos.toUInt32 >>> shift
  let width := 2^shift.toNat
  have cast : pos.toUInt32.toNat = pos :=
    UInt32.toNat_ofNat_of_lt' (by change pos < 2^32; omega)
  have shiftEq : shift.toNat % 32 = shift.toNat := Nat.mod_eq_of_lt (by omega)
  have frameIndex : index.toNat = pos / width := by
    rw [UInt32.toNat_shiftRight, cast, shiftEq, Nat.shiftRight_eq_div_pow]
  have valid := Nat.mul_div_le pos width
  have base : (index <<< shift).toNat = width * (pos / width) := by
    rw [UInt32.toNat_shiftLeft, shiftEq, frameIndex, Nat.shiftLeft_eq,
      Nat.mul_comm (pos / width)]
    change (width * (pos / width)) % 2^32 = width * (pos / width)
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨frameIndex, ?_⟩
  change pos - (index <<< shift).toNat = pos % width
  rw [base]
  have divided := Nat.div_add_mod pos width
  omega

/-- Decoded bytes in one logical frame. The final frame may be short. -/
def frameView (program : Bytes) (width i : Nat) : Bytes :=
  (program.drop (width * i)).take width

/-- The bytes returned by the C reader once the required frames have been
loaded. The load step accounts for work, cache eviction and rejection. -/
def readView (program : Bytes) (width pos length : Nat) : Bytes :=
  let i := pos / width
  let first := (frameView program width i).drop (pos % width)
  if length ≤ first.length then first.take length
  else first ++ (frameView program width (i + 1)).take (length - first.length)

/-- An operand that fits the source range and the scratch buffer can be
assembled from at most two adjacent logical frames. This also covers a
read ending in the short final frame. -/
theorem readView_eq (program : Bytes) (width pos length : Nat)
    (minimum : 520 ≤ width) (operand : length ≤ 520) (fits : pos + length ≤ program.length) :
    readView program width pos length = (program.drop pos).take length := by
  let i := pos / width
  let off := pos % width
  let tail := program.drop (width * i)
  let first := (tail.take width).drop off
  have start : width * i + off = pos := Nat.div_add_mod pos width
  have inside : off < width := Nat.mod_lt pos (by omega)
  have valid : off + length ≤ tail.length := by
    simp only [tail, List.length_drop]
    omega
  have firstInside : off ≤ (tail.take width).length := by
    simp only [List.length_take]
    omega
  have adjacent : frameView program width (i + 1) = (tail.drop width).take width := by
    simp [frameView, tail, Nat.mul_add, ← List.drop_drop]
  have join : first ++ tail.drop width = program.drop pos := by
    have suffix : tail.drop off = program.drop pos := by
      simp only [tail, List.drop_drop, start]
    rw [← suffix]
    conv => rhs; rw [← List.take_append_drop width tail]
    exact (List.drop_append_of_le_length firstInside).symm
  change (if length ≤ first.length then first.take length
    else first ++ (frameView program width (i + 1)).take (length - first.length)) =
    (program.drop pos).take length
  rw [← join]
  split
  · rename_i enough
    exact (List.take_append_of_le_length enough).symm
  · rename_i crosses
    rw [adjacent, List.take_take, List.take_append,
      List.take_of_length_le (by omega : first.length ≤ length),
      Nat.min_eq_left (by omega : length - first.length ≤ width)]

/-- The wide-loop reader applies the same length and enclosing-range
checks to a three-byte length assembled across a frame boundary. -/
theorem readWideRepeat (program : Bytes) (width pos : Nat) (start limit : UInt64)
    (minimum : 520 ≤ width) (fits : pos + 3 ≤ program.length)
    (ordered : start ≤ limit) (cap : limit.toNat ≤ 4000000)
    (lo mid hi : UInt8) (field : readView program width pos 3 = [lo, mid, hi]) :
    (program.drop pos).take 3 = [lo, mid, hi] ∧
    (WideRepeat.cFits (WideRepeat.cLength lo mid hi) (limit - start) = true ↔
      let length := WideRepeat.wireLength lo mid hi
      256 ≤ length ∧ start.toNat + length ≤ limit.toNat ∧ start.toNat + length < 2^32) :=
  ⟨(readView_eq program width pos 3 minimum (by decide) fits).symm.trans field,
    WideRepeat.admits lo mid hi start limit ordered cap⟩

theorem through_source :
    throughSource = r#"static _Bool lookback_through(RsCodeSource *code, uint32_t end) {
    while (code->decoded_through < end)
        {
            if (!lookback_load(code, code->decoded_through))
                return 0;
            ++code->decoded_through;
        }
    return 1;
}"# := rfl

/-- Validate the frames from the current preflight cursor to the requested
end. A failed load prevents traversal of subsequent frames. -/
def through (load : Nat → σ → Option σ) (endPos cursor : Nat) (state : σ) : Option σ :=
  run load cursor (endPos - cursor) state
where
  run (load : Nat → σ → Option σ) (cursor : Nat) : Nat → σ → Option σ
    | 0 => some
    | n + 1 => fun state => load cursor state >>= run load (cursor + 1) n

private theorem through_run_append (load : Nat → σ → Option σ) (cursor n m : Nat) (state : σ) :
    through.run load cursor (n + m) state =
      (through.run load cursor n state >>= through.run load (cursor + n) m) := by
  induction n generalizing cursor state with
  | zero => simp [through.run]
  | succ n ih =>
    rw [show n + 1 + m = n + m + 1 by omega]
    simp only [through.run]
    cases h : load cursor state with
    | none => rfl
    | some next =>
      change through.run load (cursor + 1) (n + m) next = _
      rw [ih, show cursor + 1 + n = cursor + (n + 1) by omega]
      rfl

/-- Splitting preflight traversal into two successful reads has the same
effect as loading the entire ordered interval. In particular, validation
through a SUCCESS marker followed by the suffix visits all frames. -/
theorem through_append (load : Nat → σ → Option σ) (cursor mid endPos : Nat) (state : σ)
    (start_le : cursor ≤ mid) (mid_le : mid ≤ endPos) :
    through load endPos cursor state =
      (through load mid cursor state >>= through load endPos mid) := by
  unfold through
  rw [show endPos - cursor = (mid - cursor) + (endPos - mid) by omega,
    through_run_append, show cursor + (mid - cursor) = mid by omega]

end RegScript.CSource.Lookback
