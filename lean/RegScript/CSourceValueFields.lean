import RegScript.CSourceFrontend
import RegScript.CValueOps
import RegScript.CValueSlice
import RegScript.CValueJoinBits

namespace RegScript.CSource.BaseValue
open VM

private def fieldLines (n : Nat) := [
  "static uint8_t field(RsSpan data, size_t bit, unsigned int width) {",
  "    unsigned int avail = " ++ toString n ++ " - bit % 8;",
  "    unsigned int value = data.data[bit / 8];", "    if (width <= avail)",
  "        value >>= avail - width;", "    else {", "        unsigned int extra = width - avail;",
  "        value = (value << extra) | (data.data[bit / 8 + 1] >> (8 - extra));", "    }",
  "    return (uint8_t)(value & ((1U << width) - 1));", "}"]

private def fieldBody : {n : Nat // (cHandlerLines! "values.c" "field") = fieldLines n} :=
  ⟨8, by decide +kernel⟩

private def fieldWord (a : UInt8) (next : Unit → UInt8) (off width : UInt8) : UInt8 :=
  let avail := fieldBody.val.toUInt32 - off.toUInt32
  let w := width.toUInt32
  let value := if w ≤ avail then a.toUInt32 >>> (avail - w) else
    let extra := w - avail
    (a.toUInt32 <<< extra) ||| ((next ()).toUInt32 >>> (8 - extra))
  (value &&& ((1 <<< w) - 1)).toUInt8

private theorem fieldWord_eq (a b off w : UInt8) (off8 : off < 8) (w1 : 0 < w) (w8 : w ≤ 8) :
    fieldWord a (fun _ => b) off w = (windowField a b (16 - (off + w)) w).toUInt8 := by
  have offL : off.toNat < 8 := off8
  have wL : 0 < w.toNat := w1
  have wH : w.toNat ≤ 8 := w8
  have os : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 ∨ off = 4 ∨ off = 5 ∨ off = 6 ∨ off = 7 := by simp only [← UInt8.toNat_inj, UInt8.reduceToNat]; omega
  have ws : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 := by simp only [← UInt8.toNat_inj, UInt8.reduceToNat]; omega
  have smallA : a.toNat < 256 := a.toNat_lt
  have smallB : b.toNat < 256 := b.toNat_lt
  have join (n m : Nat) (split : n + m = 8) :
      ((a.toNat <<< n) % 4294967296 ||| (b.toNat >>> m)) = (a.toNat <<< n) + (b.toNat >>> m) := by
    have bound : 2^n ≤ 2^8 := Nat.pow_le_pow_right (by decide) (by omega)
    have exactA : a.toNat <<< n < 4294967296 := by
      have le := Nat.mul_le_mul (Nat.le_of_lt smallA) bound
      rw [Nat.shiftLeft_eq]; omega
    have low : b.toNat >>> m < 2^n := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, split]
      exact smallB
    rw [Nat.mod_eq_of_lt exactA, ← Nat.shiftLeft_add_eq_or_of_lt low]
  have shift : ((16 : UInt8) - (off+w)).toNat = 16-(off.toNat+w.toNat) := by
    have le : off+w ≤ 16 := by simp [UInt8.le_iff_toNat_le, UInt8.toNat_add]; omega
    simp [UInt8.toNat_sub_of_le _ _ le, UInt8.toNat_add, Nat.mod_eq_of_lt (show off.toNat + w.toNat < 256 by omega)]
  have geom := windowField_toNat a b (16 - (off+w)) w (by omega) wH
  rw [shift] at geom
  have cap : 2^w.toNat ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < 2) wH
  have truncate (v : UInt32) :
      ((v &&& ((1 <<< w.toUInt32)-1)).toUInt8).toNat = v.toNat % 2^w.toNat := by
    have power : ((1 : UInt32) <<< w.toUInt32).toNat = 2^w.toNat := by
      simp [UInt32.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : w.toNat < 32),
        Nat.mod_eq_of_lt (by omega : 2^w.toNat < 2^32)]
    have one : (1 : UInt32) ≤ (1 <<< w.toUInt32) :=
      UInt32.le_iff_toNat_le.mpr (power ▸ Nat.two_pow_pos _)
    rw [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_sub_of_le _ _ one, power]
    change (v.toNat &&& (2^w.toNat - 1)) % 256 = _
    rw [Nat.and_two_pow_sub_one_eq_mod]; apply Nat.mod_eq_of_lt
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) cap
  apply UInt8.toNat_inj.mp
  unfold fieldWord
  rw [show fieldBody.val.toUInt32 = 8 from rfl]
  simp only [truncate, UInt16.toNat_toUInt8, geom]
  rcases os with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases ws with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [UInt32.toNat_shiftRight,
      UInt32.toNat_shiftLeft, UInt32.toNat_or, UInt8.toNat_toUInt32]
  all_goals try simp (disch := decide) only [join]
  all_goals simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] <;> omega

/-- Select bytes by address. Only the spanning branch of the C helper
evaluates the load of the following byte. -/
def fieldAt (data : Bytes) (bit : Nat) (w : UInt8) : UInt8 :=
  match data.drop (bit / 8) with
  | [] => 0
  | a :: tail => fieldWord a (fun _ => tail.headD 0) (bit % 8).toUInt8 w

theorem fieldAt_eq (data : Bytes) (bit : Nat) (w : UInt8) (w1 : 0 < w.toNat) (w8 : w.toNat ≤ 8)
    (fits : bit + w.toNat ≤ 8 * data.length) :
    fieldAt data bit w = UInt8.ofNat (field (unsigned data) (8*data.length) bit w.toNat) := by
  let i := bit / 8
  let pre := data.take i
  let off := (bit % 8).toUInt8
  have iSmall : i < data.length := by dsimp [i]; omega
  have len : pre.length = i := by simp [pre, Nat.min_eq_left (Nat.le_of_lt iSmall)]
  have offset : off.toNat = bit % 8 := Nat.mod_eq_of_lt (by omega)
  have align : 8*pre.length + off.toNat = bit := by rw [len, offset]; dsimp [i]; omega
  have low : off.toNat < 8 := by rw [offset]; omega
  have shift : (16 : UInt8) - (off + w) = UInt8.ofNat (16 - (off.toNat + w.toNat)) := by
    apply UInt8.toNat_inj.mp
    have le : off + w ≤ 16 := by
      simp only [UInt8.le_iff_toNat_le, UInt8.toNat_add, UInt8.reduceToNat]; omega
    rw [UInt8.toNat_sub_of_le _ _ le]
    simp only [UInt8.toNat_add, UInt8.toNat_ofNat']
    change 16 - ((off.toNat + w.toNat) % 256) = (16 - (off.toNat + w.toNat)) % 256
    omega
  have word (a b : UInt8) := fieldWord_eq a b off w
    (show off < 8 from low) (show 0 < w from w1) (show w ≤ 8 from w8)
  have splitData : pre ++ data.drop i = data := List.take_append_drop ..
  unfold fieldAt
  change (match data.drop i with | [] => _ | a :: tail => fieldWord a _ off w) = _
  cases suffix : data.drop i with
  | nil =>
    have := List.length_drop (i := i) (l := data)
    rw [suffix] at this; simp at this; omega
  | cons a more =>
    cases more with
    | nil =>
      rw [suffix] at splitData
      have span : off.toNat + w.toNat ≤ 8 := by
        have size := congrArg List.length splitData
        simp at size; omega
      have geom := field_final_byte pre a off w low w1 span
      rw [align, splitData] at geom
      simp [word, shift, geom]
    | cons b rest =>
      rw [suffix] at splitData
      have dataEq : pre ++ [a,b] ++ rest = data := by simpa [List.append_assoc] using splitData
      have geom := field_two_bytes pre rest a b off w low w1 w8
      rw [align, dataEq] at geom
      simp [word, shift, geom]

private def digitsLines (limit : Nat) := [
  "static _Bool digits(Machine *m, Reader *r, unsigned int dst) {", "    RsSpan value;",
  "    uint8_t offset, width, count, result[" ++ toString limit ++ "];",
  "    if (!rs_operand(m, r, &value) || !rs_byte(r, &offset) || !rs_byte(r, &width) || !rs_byte(r, &count) || width < 1 || width > 8 || count < 1 || count > " ++ toString limit ++ " || offset + (size_t)width * count > 8 * value.len || !debit(m, count))",
  "        return 0;", "    for (unsigned int i = 0; i < count; ++i)",
  "        result[i] = field(value, offset + i * width, width);",
  "    return rs_write_value(m, dst, (RsSpan){result, count});", "}"]

def digitsBody : {n : Nat // (cHandlerLines! "values.c" "digits") = digitsLines n} :=
  ⟨64, by decide +kernel⟩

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

def sliceBody : {n : Nat // (cHandlerLines! "values.c" "slice") = sliceLines true n ∨
    (cHandlerLines! "values.c" "slice") = sliceLines false n} := ⟨63, by decide +kernel⟩

def emit (data : Bytes) (offset bits : Nat) : Nat → Bytes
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

def bitOutput (data : Bytes) (off bits width : Nat) :=
  List.replicate (width - units bits) (0 : UInt8) ++ emit data off bits (units bits)

theorem bitOutput_eq (data : Bytes) (off bits width : Nat) (fits : off + bits ≤ 8 * data.length)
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

def byteOutput (data : Bytes) (start size width : Nat) :=
  List.replicate (width-size) (0 : UInt8) ++ (data.drop start).take size

theorem byteOutput_eq (data : Bytes) (start size width : Nat) (fits : start + size ≤ data.length)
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

private def uintLines (width shift : Nat) := [
  "static _Bool write_uint(Machine *m, unsigned int dst, uint64_t value, unsigned int width) {",
  "    uint8_t out[" ++ toString width ++ "];",
  "    if (!width || width > sizeof (out))", "        return 0;",
  "    for (unsigned int i = width; i > 0; --i) {", "        out[i - 1] = (uint8_t)value;",
  "        value >>= " ++ toString shift ++ ";", "    }",
  "    return value == 0 && rs_write_value(m, dst, (RsSpan){out, width});", "}"]

def uintBody : {p : Nat × Nat // (cHandlerLines! "values.c" "write_uint") = uintLines p.1 p.2} :=
  ⟨(8,8), by decide +kernel⟩

/-- Serialize the low bytes from right to left and return the unconsumed word. -/
def uintLoop (shift : UInt64) : Nat → UInt64 → UInt64 × Bytes
  | 0, v => (v, [])
  | i+1, v =>
    let (rest, bytes) := uintLoop shift i (v >>> shift)
    (rest, bytes ++ [v.toUInt8])

theorem uintLoop_eq (width : Nat) (v : UInt64) :
    (uintLoop 8 width v).1.toNat = v.toNat / 256^width ∧
    (uintLoop 8 width v).2 = bigEndian v.toNat width := by
  induction width generalizing v with
  | zero => simp [uintLoop, bigEndian]
  | succ w ih =>
    obtain ⟨rem, bytes⟩ := ih (v >>> 8)
    simp only [uintLoop, rem, bytes, UInt64.toNat_shiftRight, UInt64.reduceToNat, Nat.reduceMod]
    constructor
    · simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    · simp only [bigEndian, List.range_succ_eq_map, List.reverse_cons, List.map_append,
        ← List.map_reverse, List.map_map, List.map_cons, Nat.mul_zero, Nat.shiftRight_zero,
        List.map_nil]
      congr 1
      apply List.map_congr_left
      intro i _
      simp [Nat.mul_succ, Nat.add_comm, Nat.shiftRight_add]

private def sumLines (max : Nat) := [
  "static _Bool sum_abs(Machine *m, Reader *r, unsigned int dst) {", "    RsSpan value;",
  "    uint8_t pivot, width;",
  "    if (!rs_operand(m, r, &value) || !rs_byte(r, &pivot) || !rs_byte(r, &width) || value.len > " ++
    toString max ++ " || !debit(m, value.len))", "        return 0;", "    unsigned int sum = 0;",
  "    for (size_t i = 0; i < value.len; ++i) {", "        unsigned int x = value.data[i];",
  "        sum += x >= pivot ? x - pivot : pivot - x;", "    }",
  "    return write_uint(m, dst, sum, width);", "}"]

def sumBody : {max : Nat // (cHandlerLines! "values.c" "sum_abs") = sumLines max} :=
  ⟨64, by decide +kernel⟩

def sumLoop (v : Bytes) (pivot : UInt8) : UInt32 :=
  v.foldl (fun acc b => acc + absTerm b pivot) 0

theorem sumLoop_exact (v : Bytes) (pivot : UInt8) (bound : v.length ≤ 64) :
    (sumLoop v pivot).toNat = absTotal v pivot := by
  have fold (bs : Bytes) (a : Nat) :
      bs.foldl (fun acc b => acc + absTerm b pivot) a.toUInt32 =
      (bs.foldl (fun acc b => acc + (absTerm b pivot).toNat) a).toUInt32 := by
    induction bs generalizing a with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons, ← ih]
      congr 1
      apply UInt32.toNat_inj.mp
      simp [UInt32.toNat_add, Nat.mod_add_mod]
  have small := absTotal_bound v pivot
  unfold sumLoop
  rw [show (0 : UInt32) = (0 : Nat).toUInt32 from rfl, fold]
  exact UInt32.toNat_ofNat_of_lt' (by change absTotal v pivot < 2^32; omega)

private def readLines (shift : Nat) := [
  "static uint64_t read_uint(RsSpan bytes) {", "    uint64_t value = 0;",
  "    for (size_t i = 0; i < bytes.len; ++i)",
  "        value = (value << " ++ toString shift ++ ") | bytes.data[i];",
  "    return value;", "}"]

private def readBody : {n : Nat // (cHandlerLines! "values.c" "read_uint") = readLines n} :=
  ⟨8, by decide +kernel⟩

def readUint (bs : Bytes) : UInt64 :=
  bs.foldl (fun acc b => (acc <<< readBody.val.toUInt64) ||| b.toUInt64) 0

theorem readUint_eq (bs : Bytes) (short : bs.length ≤ 8) :
    (readUint bs).toNat = unsigned bs := by
  have step (w : UInt64) (b : UInt8) : (w <<< (8 : UInt64)) ||| b.toUInt64 = w * 256 + b.toUInt64 := by
    have low : b.toNat < 2^8 := b.toNat_lt
    have small : b.toNat < 2^64 := by omega
    have packed := congrArg (fun n => n % 2^64) (Nat.shiftLeft_add_eq_or_of_lt low w.toNat)
    simp only [Nat.or_mod_two_pow, Nat.mod_eq_of_lt small, Nat.shiftLeft_eq] at packed
    apply UInt64.toNat_inj.mp
    simpa [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_add, UInt64.toNat_mul,
      Nat.shiftLeft_eq, Nat.mod_add_mod] using packed.symm
  simpa only [readUint, readBody, show (8 : Nat).toUInt64 = 8 from rfl, step, readWord]
    using readWord_correct bs short

private def joinLines (n : Nat) (maxWord : String) := [
  "static _Bool join_bits(Machine *m, Reader *r, unsigned int dst) {", "    RsSpan high, low;",
  "    uint8_t shift, width;",
  "    if (!rs_operand(m, r, &high) || !rs_operand(m, r, &low) || high.len > 8 || low.len > 8 || !rs_byte(r, &shift) || !rs_byte(r, &width) || shift > " ++ toString n ++ ")",
  "        return 0;", "    uint64_t a = read_uint(high), b = read_uint(low);",
  "    if (shift == " ++ toString n ++ ")", "        return a == 0 && write_uint(m, dst, b, width);",
  "    if (b >> shift || a > (" ++ maxWord ++ " >> shift))", "        return 0;",
  "    return write_uint(m, dst, (a << shift) | b, width);", "}"]

def joinBody : {n : Nat // ["18446744073709551615ULL", "18446744073709551615UL",
    "(18446744073709551615ULL)", "(18446744073709551615UL)"].any (fun maxWord =>
      cHandlerLines! "values.c" "join_bits" == joinLines n maxWord) = true} := ⟨64, by decide +kernel⟩

def joinWord (a b : UInt64) (shift : UInt8) : Option UInt64 := do
  guard (shift.toNat ≤ joinBody.val)
  if shift.toNat = joinBody.val then
    guard (a = 0)
    return b
  guard (b >>> shift.toUInt64 = 0)
  guard (a ≤ ((18446744073709551615 : UInt64) >>> shift.toUInt64))
  return (a <<< shift.toUInt64) ||| b

private theorem fits {a b s : Nat} (range : s < 64) (low : b < 2^s) :
    a ≤ (2^64 - 1) / 2^s ↔ (a <<< s) + b < 2^64 := by
  have p : 0 < 2^s := Nat.two_pow_pos _
  have factor : 2^64 = 2^(64-s) * 2^s := by rw [← Nat.pow_add]; congr 1; omega
  have quot : (a * 2^s + b) / 2^s = a := by
    rw [Nat.mul_comm a _, Nat.mul_add_div p, Nat.div_eq_of_lt low, Nat.add_zero]
  rw [Nat.le_div_iff_mul_le p, Nat.shiftLeft_eq]
  have lt : a * 2^s ≤ 2^64 - 1 ↔ a * 2^s < 2^64 := by omega
  rw [lt, factor, Nat.mul_lt_mul_right p, ← Nat.div_lt_iff_lt_mul p, quot]

theorem joinWord_eq (a b : UInt64) (shift : UInt8) :
    let v := (a.toNat <<< shift.toNat) + b.toNat
    joinWord a b shift = if shift.toNat ≤ 64 ∧ b.toNat < 2^shift.toNat ∧ v < 2^64
      then some v.toUInt64 else none := by
  intro v
  unfold joinWord
  dsimp only [joinBody]
  by_cases bound : shift.toNat ≤ 64
  · by_cases edge : shift.toNat = 64
    · have low := b.toNat_lt
      have z : a = 0 ↔ a.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
      simp only [v, edge, Nat.shiftLeft_eq, guard, Nat.le_refl, ↓reduceIte, bind, pure,
        Option.bind_some, low, true_and, z]
      by_cases az : a.toNat = 0
      · simp [az, low]
      · have big : ¬(a.toNat * 2^64 + b.toNat < 2^64) := by omega
        simp [az, big, failure]
    · have short : shift.toNat < 64 := by omega
      have count : shift.toUInt64.toNat % 64 = shift.toNat := by simp [Nat.mod_eq_of_lt short]
      have lo : b >>> shift.toUInt64 = 0 ↔ b.toNat < 2^shift.toNat := by
        rw [← UInt64.toNat_inj, UInt64.toNat_shiftRight, count, Nat.shiftRight_eq_div_pow]
        change _ / _ = 0 ↔ _
        simp [Nat.div_eq_zero_iff]
      have hi : a ≤ ((18446744073709551615 : UInt64) >>> shift.toUInt64) ↔
          a.toNat ≤ (2^64-1)/2^shift.toNat := by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_shiftRight, count, Nat.shiftRight_eq_div_pow]; rfl
      simp only [guard, bound, edge, ↓reduceIte, bind, pure, Option.bind_some, true_and, lo, hi]
      by_cases low : b.toNat < 2^shift.toNat
      · simp only [fits (a := a.toNat) short low]
        by_cases cap : v < 2^64
        · have below : a.toNat <<< shift.toNat < 2^64 := by dsimp [v] at cap; omega
          have word : (a <<< shift.toUInt64 ||| b).toNat = v := by
            simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, count, Nat.mod_eq_of_lt below,
              ← Nat.shiftLeft_add_eq_or_of_lt low, v]
          simpa [low, cap, v, failure] using congrArg some (UInt64.toNat_inj.mp
            (word.trans (UInt64.toNat_ofNat_of_lt' cap).symm))
        · simp [low, v, cap, failure] at *
      · simp [low, failure]
  · simp [guard, bound, failure]

end RegScript.CSource.BaseValue
