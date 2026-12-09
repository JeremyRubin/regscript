import RegScript.CSourceBaseValueDigits
import RegScript.CValueSlice

namespace RegScript.CSource.BaseValue
open VM MixedExec

private def sliceLines (fortified : Bool) (mask : Nat) := [
  "static _Bool slice(Machine *m, Reader *r, unsigned int dst) {",
  "    uint8_t flags, start, length, width, result[255];", "    RsSpan value;",
  "    if (!rs_byte(r, &flags) || !rs_source(m, flags & " ++ toString mask ++ ", &value) || !rs_byte(r, &start) || !rs_byte(r, &length) || !rs_byte(r, &width) || !width)",
  "        return 0;", "    size_t offset = start;", "    if (flags & 64) {",
  "        if (!m->in_loop)", "            return 0;", "        offset += m->ordinal * (unsigned int)length;",
  "    }", "    _Bool byte_mode = (flags & 128) != 0;", "    size_t bits = byte_mode ? 8U * length : length;",
  "    if (byte_mode)", "        offset *= 8;",
  "    if (offset + bits > 8 * value.len || bits > 8U * width || !debit(m, units(width, 8)))",
  "        return 0;", "    size_t padding = width - units(bits, 8);",
  if fortified then "    __builtin___memset_chk(result, 0, padding, __builtin_object_size(result, 0));"
  else "    memset(result, 0, padding);",
  "    if (byte_mode) {", "        if (length)",
  if fortified then "            __builtin___memcpy_chk(result + padding, value.data + offset / 8, length, __builtin_object_size(result + padding, 0));"
  else "            memcpy(result + padding, value.data + offset / 8, length);",
  "    } else {", "        for (size_t i = padding; i < width; ++i) {",
  "            unsigned int n = bits % 8 ? (unsigned int)(bits % 8) : 8;",
  "            result[i] = field(value, offset, n);", "            offset += n;", "            bits -= n;",
  "        }", "    }", "    return rs_write_value(m, dst, (RsSpan){result, width});", "}"]

private def sliceBody : {n : Nat // (cHandlerLines! "values.c" "slice") = sliceLines true n ∨
    (cHandlerLines! "values.c" "slice") = sliceLines false n} := ⟨63, by decide +kernel⟩

private def emit (data : Bytes) (offset bits : Nat) : Nat → Bytes
  | 0 => []
  | k+1 =>
    let n := if bits % 8 = 0 then 8 else bits % 8
    fieldAt data offset n.toUInt8 :: emit data (offset+n) (bits-n) k

private theorem emit_len (data : Bytes) (off bits k : Nat) : (emit data off bits k).length = k := by
  induction k generalizing off bits <;> simp [emit, *]

private theorem emit_byte (data : Bytes) (off bits k i : Nat) (len : k = units bits)
    (hi : i < k) (fits : off + bits ≤ 8 * data.length) :
    (emit data off bits k)[i]'(by simpa [emit_len] using hi) =
      let sh := 8 * (k - 1 - i)
      let n := min 8 (bits - sh)
      UInt8.ofNat (field (unsigned data) (8*data.length) (off + bits - sh - n) n) := by
  induction k generalizing off bits i with
  | zero => omega
  | succ k ih =>
    simp only [units] at len
    let n := if bits % 8 = 0 then 8 else bits % 8
    have decomposition : bits = n + 8*k := by dsimp [n]; split <;> omega
    have nonzero : 0 < n := by dsimp [n]; split <;> omega
    have bound : n ≤ 8 := by dsimp [n]; split <;> omega
    have nat : n.toUInt8.toNat = n := Nat.mod_eq_of_lt (by omega)
    cases i with
    | zero =>
      change fieldAt data off n.toUInt8 = _
      rw [fieldAt_eq _ _ _ (by omega) (by omega) (by omega), nat]
      simp only [Nat.sub_zero, Nat.add_sub_cancel]
      rw [show bits - 8*k = n by omega, Nat.min_eq_right bound]
      congr 2; omega
    | succ i =>
      have nextLen : k = units (bits - n) := by unfold units; omega
      have rest := ih (off+n) (bits-n) i nextLen (by omega) (by omega)
      change (emit data (off+n) (bits-n) k)[i]'(by rw [emit_len]; omega) = _
      rw [rest]
      dsimp only
      have width : 8 * (k - 1 - i) + 8 ≤ bits-n := by omega
      have one : k + 1 - 1 - (i + 1) = k - 1 - i := by omega
      rw [one, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      congr 2; omega

private def bitOutput (data : Bytes) (off bits width : Nat) :=
  List.replicate (width - units bits) (0 : UInt8) ++ emit data off bits (units bits)

private theorem bitOutput_eq (data : Bytes) (off bits width : Nat) (fits : off + bits ≤ 8 * data.length)
    (room : bits ≤ 8 * width) :
    bitOutput data off bits width =
      bigEndian (field (unsigned data) (8*data.length) off bits) width := by
  have cap : units bits ≤ width := by unfold units; omega
  apply List.ext_getElem
  · simp [bitOutput, emit_len]; omega
  · intro i _ hr
    have hi : i < width := by simpa using hr
    rw [slice_byte _ _ _ _ _ _ hi fits]
    dsimp only
    by_cases pad : i < width - units bits
    · have padded : bits ≤ 8*(width-1-i) := by unfold units at pad; omega
      simp [bitOutput, pad, padded]
    · have used : ¬ bits ≤ 8*(width-1-i) := by unfold units at pad; omega
      simp only [bitOutput, List.getElem_append, List.length_replicate, pad, ↓reduceDIte, used, ↓reduceIte]
      rw [emit_byte _ _ _ _ _ rfl (by omega) fits]
      dsimp only
      rw [show units bits - 1 - (i - (width - units bits)) = width - 1 - i by omega]

private def byteOutput (data : Bytes) (start size width : Nat) :=
  List.replicate (width-size) (0 : UInt8) ++ (data.drop start).take size

private theorem byteOutput_eq (data : Bytes) (start size width : Nat) (fits : start + size ≤ data.length)
    (room : size ≤ width) :
    byteOutput data start size width =
      bigEndian (field (unsigned data) (8*data.length) (8*start) (8*size)) width := by
  apply List.ext_getElem
  · simp [byteOutput, Nat.min_eq_left (show size ≤ data.length - start by omega)]; omega
  · intro i _ hr
    have hi : i < width := by simpa using hr
    rw [slice_byte_mode _ _ _ _ _ _ hi room (by omega)]
    by_cases pad : i < width - size
    · simp [byteOutput, pad]
    · simp only [byteOutput, List.getElem_append, List.length_replicate, pad, ↓reduceDIte,
        ↓reduceIte, List.getElem_take, List.getElem_drop]
      let pos := start + (i - (width-size))
      have hp : pos < data.length := by dsimp [pos]; omega
      have decomp : data.take pos ++ [data[pos]] ++ data.drop (pos+1) = data := by
        rw [List.take_append_getElem hp, List.take_append_drop]
      have aligned := slice_aligned_byte (data.take pos) (data.drop (pos+1)) data[pos]
      rw [decomp, List.length_take, Nat.min_eq_left (Nat.le_of_lt hp)] at aligned
      exact aligned.symm

private def source (e : Env σ) (s : State σ) (ord : Option UInt8) (sel : UInt8) :=
  (Operand.source e.fetch e.layout s.cells.memory ord sel).map (Operand.Borrow.bytes s.cells.memory)

private theorem source_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (sel : UInt8)
    {sizeMax budget : Nat} (good : Valid e s sizeMax budget) :
    source e s ord sel = (view e s).source (ord.map UInt8.toNat) sel := by
  obtain ⟨_, _, ⟨free, owns⟩, resident, _⟩ := good
  have rel := Operand.source_eq e.fetch e.d e.sized e.layout s.cells free owns resident
    {e.vm with work := s.work.remaining.toNat, site := s.cache.site.toNat,
               stream := s.stream.unread e.witness} ord sel
  change Option.Rel _ _ ((view e s).source _ sel) at rel
  unfold source
  cases a : Operand.source e.fetch e.layout s.cells.memory ord sel <;> rw [a] at rel
  all_goals
    cases b : (view e s).source (ord.map UInt8.toNat) sel <;> rw [b] at rel
    all_goals first | rfl | cases rel
  exact congrArg some ‹_ ∧ _›.2

private def payload (abi : Charge.SizeABI) (data : Bytes) (bytes : Bool) (off bits : Nat)
    (size width : UInt8) :=
  let padding := width.toNat - Charge.spanUnits abi bits 8
  List.replicate padding (0 : UInt8) ++
    if bytes then (data.drop (off/8)).take size.toNat else emit data off bits (width.toNat-padding)

private theorem byteUnits (abi : Charge.SizeABI) (size : UInt8) :
    Charge.spanUnits abi (size.toNat * 8) 8 = size.toNat := by
  have eq : ∀ n : Fin 256, Charge.spanUnits .word32 (n.val * 8) 8 = n.val ∧
    Charge.spanUnits .word64 (n.val * 8) 8 = n.val := by decide +kernel
  have both := eq ⟨_,size.toNat_lt⟩
  cases abi <;> first | exact both.1 | exact both.2

private theorem payload_eq (abi : Charge.SizeABI) (data : Bytes) (bytes : Bool) (start : Nat)
    (size width : UInt8) :
    let unit := if bytes then 8 else 1
    let bits := size.toNat * unit
    let offset := start * unit
    offset + bits ≤ 8 * data.length → bits ≤ 8*width.toNat →
      payload abi data bytes offset bits size width =
      bigEndian (field (unsigned data) (8*data.length) offset bits) width.toNat := by
  intro unit bits offset fits room
  cases bytes with
  | true =>
    change start*8 + size.toNat*8 ≤ 8*data.length at fits
    change size.toNat*8 ≤ 8*width.toNat at room
    simpa [unit, bits, offset, payload, byteOutput, byteUnits, Nat.mul_comm 8]
      using byteOutput_eq data start size.toNat width.toNat (by omega) (by omega)
  | false =>
    change start*1 + size.toNat*1 ≤ 8*data.length at fits
    change size.toNat*1 ≤ 8*width.toNat at room
    have cap : units size.toNat ≤ width.toNat := by unfold units; omega
    have small := size.toNat_lt
    simpa [unit, bits, offset, payload, bitOutput, Charge.spanUnits_eq abi _ (by omega : size.toNat ≤ 520),
      Nat.sub_sub_self cap] using bitOutput_eq data start size.toNat width.toNat (by omega) (by omega)

private def ordinal (flags : UInt8) (ord : Option UInt8) : Option Nat :=
  if flags.toNat &&& 64 != 0 then ord.map UInt8.toNat else some 0

def slice (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) : Option (State σ) := do
  let (flags, r) ← Reader.byte? e.program s.code
  let v ← source e s ord (flags &&& sliceBody.val.toUInt8)
  let (start, r) ← Reader.byte? e.program r
  let (size, r) ← Reader.byte? e.program r
  let (width, r) ← Reader.byte? e.program r
  guard (width ≠ 0)
  let i ← ordinal flags ord
  let bytes := flags &&& 128 != 0
  let unit := if bytes then 8 else 1
  let offset := (start.toNat + i*size.toNat) * unit
  let bits := size.toNat * unit
  guard (offset + bits ≤ 8*v.length ∧ bits ≤ 8*width.toNat)
  let paid ← pay s (Charge.spanUnits e.abi width.toNat 8)
  put e paid r dst (payload e.abi v bytes offset bits size width)

theorem slice_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (header flags start size width : UInt8)
    (family : header.toNat / 16 = 3) (tail : Bytes) {sizeMax budget : Nat}
    (good : Valid e s sizeMax budget) (small : budget < 2^32)
    (wire : s.code.unread e.program = flags :: start :: size :: width :: tail) :
    Option.Rel (fun next vm => next.code.unread e.program = tail ∧ Valid e next sizeMax budget ∧
      view e next = vm) (slice e s ord (header.toNat % 16))
      (base e.ctx (ord.map UInt8.toNat) header [flags,start,size,width] (view e s)) := by
  obtain ⟨rf, live₁, rest₁⟩ := advance good.1 wire
  obtain ⟨rs, live₂, rest₂⟩ := advance live₁ rest₁
  obtain ⟨rn, live₃, rest₃⟩ := advance live₂ rest₂
  obtain ⟨rw', live₄, rest₄⟩ := advance live₃ rest₃
  unfold slice
  simp only [rf, bind, Option.bind_some, show sliceBody.val.toUInt8 = 63 from rfl, source_eq e s ord _ good]
  cases lookup : (view e s).source (ord.map UInt8.toNat) (flags &&& 63) with
  | none => simp [base, family, lookup]
  | some v =>
    simp only [Option.bind_some, rs, rn, rw']
    have mode : (flags &&& 128 != 0) = decide (flags.toNat ≥ 128) := by
      have table : ∀ i : Fin 256, (i.val.toUInt8 &&& 128 != 0) = decide (i.val ≥ 128) := by decide +kernel
      simpa using table ⟨_, flags.toNat_lt⟩
    unfold ordinal
    cases idx : (if flags.toNat &&& 64 != 0 then ord.map UInt8.toNat else some 0) with
    | none =>
      by_cases flag : flags.toNat &&& 64 = 0
      · simp [flag] at idx
      · cases ord <;> simp [flag] at idx
        by_cases z : width = 0 <;> simp [base, family, flag, z, guard, failure]
    | some i =>
      rw [slice_base _ _ _ _ _ _ _ _ _ _ family lookup idx]
      let bytes := flags &&& 128 != 0
      let unit := if bytes then 8 else 1
      let offset := (start.toNat + i*size.toNat) * unit
      let bits := size.toNat * unit
      have unit_eq : unit = (if flags.toNat ≥ 128 then 8 else 1) := by simp [unit, bytes, mode]
      by_cases z : width = 0
      · simp [guard, z, failure]
      · have yes : (width != 0) = true := bne_iff_ne.mpr z
        simp only [guard, if_pos z, pure, bind, Option.bind_some, yes, Bool.true_and, Bool.and_eq_true,
          decide_eq_true_eq, ← unit_eq]
        change Option.Rel _
          ((if offset+bits ≤ 8*v.length ∧ bits ≤ 8*width.toNat then some () else none).bind fun _ =>
            (pay s (Charge.spanUnits e.abi width.toNat 8)).bind fun paid =>
              put e paid _ _ (payload e.abi v bytes offset bits size width))
          ((if bits ≤ 8*width.toNat ∧ offset+bits ≤ 8*v.length then some () else none).bind fun _ =>
            ((view e s).debit (units width.toNat)).bind fun paid => paid.write _
              (bigEndian (field (unsigned v) (8*v.length) offset bits) width.toNat))
        by_cases inRange : offset + bits ≤ 8*v.length <;> by_cases room : bits ≤ 8*width.toNat
        all_goals try (solve | simp [room, inRange])
        simp only [room, inRange, and_self, ↓reduceIte, Option.bind_some]
        have wsmall := width.toNat_lt
        rw [Charge.spanUnits_eq _ _ (by omega)]
        rw [payload_eq e.abi v bytes _ _ _ inRange room]
        have payLaw := pay_eq e s (units width.toNat) good small
        cases paid : pay s (units width.toNat) <;> rw [paid] at payLaw
        all_goals
          cases vm : (view e s).debit (units width.toNat) <;> rw [vm] at payLaw
          all_goals cases payLaw
        case none.none.none => exact .none
        case some.some.some next m rel =>
          obtain ⟨_, fresh, rfl⟩ := rel
          exact put_eq e _ _ _ _ fresh live₄ rest₄

end RegScript.CSource.BaseValue
