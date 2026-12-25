import RegScript.RVReader
import RegScript.CPolicyFrame

/-! The long form of CompactSize uses six instructions per payload
byte. The cursor advances before the payload loads and the result
store precedes the minimality check, even on rejection. -/
namespace RegScript.RVReader
open RV64

section Execution
variable (m : Alu)

private def finish (rounds out code value : Nat) : Trace :=
  let ret := fun min => Trace.ret (m.xor (m.ltU value min) 1)
  .write 8 (m.plus out 0) value <|
    if rounds = 0 then .fault else
    if code = m.plus 0 1 then
      if code ≠ 0 then ret 65536 else ret (m.plus 0 253)
    else if code ≠ 0 then ret (m.left (m.plus 0 1) 32)
    else if rounds = 1 then .fault else ret (m.plus 0 253)

/-- After the 23 instructions through the payload setup, 57 remain
for the loop and final comparison. With `n` full iterations left
there are `6*n+3` instructions. The fuel cutoffs are unreachable on
the legal widths, including the shorter epilogue for 8 bytes. -/
private def digits (out code stop : Nat) : Nat → Nat → Nat → Nat → Trace
  | 0, p, _, _ => .read 1 (m.plus p 0) fun _ => .fault
  | n+1, p, shift, acc =>
    .read 1 (m.plus p 0) fun b =>
    let v := m.join (m.left b (shift % 64)) acc
    if m.plus p 1 ≠ stop then
      digits out code stop n (m.plus p 1) (m.plus shift 8) v
    else finish m n out code v

private def afterTag (r out data len pos tag : Nat) : Trace :=
  if m.plus 0 252 < tag then
    let code := m.plus tag (2^64-253)
    let width := m.leftWord (m.plus 0 2) code
    let first := m.plus pos 1
    if m.minus len first ≥ width then
      let stop := m.plus (m.plus (m.plus pos width) data) 1
      .write 8 (m.plus r 16) (m.plus first width) <|
        digits m out code stop 9 (m.plus data first) (m.plus 0 0) (m.plus 0 0)
    else .ret (m.plus 0 0)
  else .write 8 (m.plus out 0) tag (.ret (m.plus 0 1))

private def compactEffects (r out : Nat) : Trace :=
  .read 8 (m.plus r 8) fun len =>
  .read 8 (m.plus r 16) fun pos =>
  if pos ≠ len then
    .read 8 (m.plus r 0) fun data =>
    .write 8 (m.plus r 16) (m.plus pos 1) <|
    .read 1 (m.plus (m.plus data pos) 0) (afterTag m r out data len pos)
  else .ret (m.plus 0 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem execute_compact (regs : Registers) :
    run m (load rsCompactBytes 0) 80 0 regs = compactEffects m (regs 10) (regs 11) := by rfl

end Execution

private def limit (code : Nat) : Nat :=
  if code = 0 then 253 else if code = 1 then 65536 else 4294967296

private theorem finish_matches (n out code value : Nat) (dst : out + 8 ≤ 2^64)
    (left : 0 < n) (short : n = 1 → code ≠ 0) :
    (finish rv n out code value).matches [.write 8 out value]
      (if limit code ≤ value then 1 else 0) := by
  have store : add out 0 = out := by simp [add]; omega
  have enough : code = 0 → n ≠ 1 := by intro z h; exact short h z
  by_cases z : code = 0
  · simp only [finish, rv, limit, z, enough z, Nat.ne_of_gt left, store,
      show add 0 1 = 1 by decide, show add 0 253 = 253 by decide,
      ne_eq, Nat.zero_ne_one, ↓reduceIte, not_true, Trace.matches, Trace.reaches, not_lt, and_self]
  · by_cases one : code = 1 <;>
      simp only [finish, rv, limit, z, one, Nat.ne_of_gt left, store,
        show add 0 1 = 1 by decide, show slli 1 32 = 4294967296 by decide,
        ne_eq, Nat.one_ne_zero, ↓reduceIte, not_false_eq_true, Trace.matches, Trace.reaches, not_lt, and_self]

def payloadReads (p : Nat) : Bytes → List Event
  | [] => []
  | b :: bs => .read 1 p b.toNat :: payloadReads (p+1) bs

private theorem push (i acc : Nat) (b : UInt8) (room : i < 8) (small : acc < 256^i) :
    (slli b.toNat ((8*i) % 64) ||| acc) = acc + 256^i * b.toNat ∧
    acc + 256^i * b.toNat < 256^(i+1) := by
  have bv := b.toNat_lt
  have bound : acc + 256^i * b.toNat < 256^(i+1) := by
    have h := Nat.mul_le_mul_left (256^i) (show b.toNat + 1 ≤ 256 by omega)
    rw [Nat.mul_add, Nat.mul_one] at h
    rw [Nat.pow_succ]
    omega
  have scale : 2^(8*i) = 256^i := by rw [Nat.pow_mul]
  have shift : b.toNat <<< (8*i) < 2^64 := by
    have le : 256^(i+1) ≤ 2^64 := Nat.pow_le_pow_right (n := 256) (by decide) (by omega : i+1 ≤ 8)
    rw [Nat.shiftLeft_eq, scale, Nat.mul_comm]
    omega
  refine ⟨?_, bound⟩
  rw [slli, Nat.mod_eq_of_lt (by omega : 8*i < 64), Nat.mod_eq_of_lt shift,
    ← Nat.shiftLeft_add_eq_or_of_lt (by rwa [scale]), Nat.shiftLeft_eq, scale,
    Nat.add_comm, Nat.mul_comm]

private theorem digits_match (out code : Nat) (dst : out + 8 ≤ 2^64)
    (bs : Bytes) (i p acc : Nat) (nonempty : bs ≠ []) (space : p + bs.length ≤ 2^64)
    (small : acc < 256^i) (room : i + bs.length ≤ 8) (wide : i + bs.length = 8 → code ≠ 0) :
    let value := acc + 256^i * VM.littleEndian bs
    (digits rv out code ((p+bs.length) % 2^64) (9-i) p (8*i) acc).matches
      (payloadReads p bs ++ [.write 8 out value]) (if limit code ≤ value then 1 else 0) := by
  induction bs generalizing i p acc with
  | nil => contradiction
  | cons b bs ih =>
    simp only [List.length_cons] at space room wide
    have ⟨next, fits⟩ := push i acc b (by omega) small
    have value : acc + 256^i * VM.littleEndian (b::bs) =
        acc + 256^i * b.toNat + 256^(i+1) * VM.littleEndian bs := by
      simp [VM.littleEndian, Nat.mul_add, Nat.pow_succ, Nat.mul_assoc, Nat.add_assoc]
    dsimp only
    rw [show 9-i = 9-(i+1)+1 by omega, digits, payloadReads, List.cons_append, Trace.matches, Trace.reaches]
    refine ⟨rfl, by change add p 0 = p; simp [add]; omega, b.toNat_lt, ?_⟩
    simp only [rv, next, value, List.length_cons]
    by_cases empty : bs = []
    · subst bs
      simp only [List.length_nil, Nat.zero_add, VM.littleEndian, List.foldr_nil, Nat.mul_zero,
        Nat.add_zero, add, ne_eq, not_true, ↓reduceIte, payloadReads, List.nil_append]
      exact finish_matches _ _ _ _ dst (by omega) (by intro h; apply wide; omega)
    · have more := List.length_pos_iff.mpr empty
      have cont : add p 1 ≠ (p + (bs.length+1)) % 2^64 := by
        unfold add
        by_cases final : p + (bs.length+1) = 2^64
        · rw [final, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have adv : add p 1 = p+1 := Nat.mod_eq_of_lt (by omega)
      have stride : add (8*i) 8 = 8*(i+1) := by simp [add]; omega
      rw [if_pos cont, adv, stride, show p+(bs.length+1) = p+1+bs.length by omega]
      exact ih _ _ _ empty (by omega) fits (by omega) (by intro h; apply wide; omega)

private def width (code : Nat) := 2 <<< code

def tailEvents (r out data pos : Nat) (tag : UInt8) (tail : Bytes) : List Event :=
  if tag < 253 then [.write 8 out tag.toNat] else
    let n := width (tag.toNat-253)
    if n ≤ tail.length then
      .write 8 (r+16) (pos+1+n) ::
        (payloadReads (data+(pos+1)) (tail.take n) ++
          [.write 8 out (VM.littleEndian (tail.take n))])
    else []

def compactEvents (r out data pos : Nat) (wire : Bytes) : List Event :=
  header r pos wire ++ match wire with
    | [] => []
    | tag :: tail => visit r data pos tag ++ tailEvents r out data pos tag tail

private theorem markers (tag : UInt8) (large : ¬tag < 253) :
    tag = 253 ∨ tag = 254 ∨ tag = 255 := by
  simp only [← UInt8.toNat_inj, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at *
  have := tag.toNat_lt
  omega

private theorem width_eq (tag : UInt8) (large : ¬tag < 253) :
    let code := tag.toNat-253
    let n := width code
    add tag.toNat (2^64-253) = code ∧ sllw 2 code = n ∧
      0 < n ∧ n ≤ 8 ∧ (n = 8 → code ≠ 0) := by
  rcases markers tag large with h | h | h <;> subst tag <;> decide

private theorem read_long (tag : UInt8) (tail : Bytes) (large : ¬tag < 253) :
    let code := tag.toNat-253
    let n := width code
    VM.readCompact (tag::tail) =
      if n ≤ tail.length then
        let value := VM.littleEndian (tail.take n)
        if limit code ≤ value then some (value,tail.drop n) else none
      else none := by
  have dims : (if tag = 253 then (2,253) else if tag = 254 then (4,65536)
      else (8,4294967296)) = (width (tag.toNat-253), limit (tag.toNat-253)) := by
    rcases markers tag large with h | h | h <;> subst tag <;> decide
  have fit (n : Nat) : min n tail.length = n ↔ n ≤ tail.length := by omega
  simp only [VM.readCompact, large, dims, ↓reduceIte, guard, List.length_take, fit]
  split <;> simp [failure, Alternative.failure]
  split <;> simp_all

set_option maxRecDepth 2048 in
private theorem afterTag_matches (r out data pos : Nat) (tag : UInt8) (tail : Bytes)
    (reader : r + 24 ≤ 2^64) (dst : out + 8 ≤ 2^64)
    (length : pos + 1 + tail.length < 2^64) (space : data + (pos + 1 + tail.length) ≤ 2^64) :
    (afterTag rv r out data (pos+1+tail.length) pos tag.toNat).matches
      (tailEvents r out data pos tag tail)
      (if (VM.readCompact (tag::tail)).isSome then 1 else 0) := by
  have more : 252 < tag.toNat ↔ ¬tag < 253 := by simp [UInt8.lt_iff_toNat_lt]; omega
  have first : add pos 1 = pos+1 := Nat.mod_eq_of_lt (by omega)
  have store : add out 0 = out := by simp [add]; omega
  simp only [afterTag, tailEvents, rv, show add 0 252 = 252 by decide, more,
    show add 0 2 = 2 by decide, show add 0 1 = 1 by decide, show add 0 0 = 0 by decide,
    first, remaining _ _ length, store]
  by_cases short : tag < 253
  · simp [short, Trace.matches, Trace.reaches, VM.readCompact]
  rw [read_long _ _ short]
  obtain ⟨code, count, posWidth, room, wide⟩ := width_eq tag short
  simp only [short, not_false_eq_true, ↓reduceIte, code, count, ge_iff_le]
  generalize width (tag.toNat-253) = n at *
  by_cases ok : n ≤ tail.length
  · have adr : add r 16 = r+16 := Nat.mod_eq_of_lt (by omega)
    have advance : add (pos+1) n = pos+1+n := Nat.mod_eq_of_lt (by omega)
    have start : add data (pos+1) = data+(pos+1) := Nat.mod_eq_of_lt (by omega)
    have stop : add (add (add pos n) data) 1 = (data+(pos+1)+(tail.take n).length) % 2^64 := by
      rw [List.length_take_of_le ok]
      simp only [add, Nat.mod_add_mod, show pos+n+data+1 = data+(pos+1)+n by omega]
    have len := List.length_take_of_le ok
    have visits := digits_match out (tag.toNat-253) dst (tail.take n) 0 (data+(pos+1)) 0
      (by intro e; rw [e, List.length_nil] at len; exact Nat.ne_of_lt posWidth len)
      (by omega) (by decide) (by rwa [len, Nat.zero_add]) (by rwa [len, Nat.zero_add])
    simp only [Nat.zero_add, Nat.mul_zero, Nat.sub_zero, Nat.pow_zero, Nat.one_mul] at visits
    simp only [ok, ↓reduceIte, adr, advance, start, stop]
    rw [Trace.matches, Trace.reaches]
    refine ⟨rfl, rfl, rfl, ?_⟩
    by_cases valid : limit (tag.toNat-253) ≤ VM.littleEndian (tail.take n) <;>
      simpa [rv, valid, Trace.matches] using visits
  · simp [ok, Trace.matches, Trace.reaches]

/-- Exact response and requests for every suffix. A truncated long
form consumes just its marker. A complete but nonminimal long form
consumes the payload and writes its value before returning false. -/
theorem call_compact (regs : Registers) (r out data pos : Nat) (wire : Bytes)
    (reader : r + 24 ≤ 2^64) (dst : out + 8 ≤ 2^64)
    (length : pos + wire.length < 2^64) (space : data + (pos + wire.length) ≤ 2^64) :
    (call rsCompactBytes 80 r out regs).matches (compactEvents r out data pos wire)
      (if (VM.readCompact wire).isSome then 1 else 0) := by
  rw [call, execute_compact]
  change (compactEffects rv r out).matches _ _
  cases wire with
  | nil =>
    simp [compactEffects, compactEvents, header, Trace.matches, Trace.reaches, VM.readCompact, rv, add]
    omega
  | cons tag tail =>
    have total : pos + (tag::tail).length = pos+1+tail.length := by
      rw [List.length_cons]; omega
    rw [total] at length space
    have ne : pos ≠ pos+1+tail.length := by omega
    simp only [compactEvents, header, visit, List.cons_append, List.nil_append, total]
    rw [compactEffects, Trace.matches, Trace.reaches, Trace.reaches, if_pos ne, Trace.reaches,
      Trace.reaches, Trace.reaches]
    have plus (x y : Nat) (h : x + y < 2^64) : rv.plus x y = x+y := Nat.mod_eq_of_lt h
    have ptr : rv.plus (rv.plus data pos) 0 = data+pos := by
      rw [plus _ _ (by omega : data+pos < 2^64), plus _ _ (by omega), Nat.add_zero]
    refine ⟨rfl, plus _ _ (by omega), length, rfl, plus _ _ (by omega), by omega,
      rfl, ?_, by omega, rfl, plus _ _ (by omega), plus _ _ (by omega), rfl, ptr,
      tag.toNat_lt, afterTag_matches _ _ _ _ _ _ reader dst length space⟩
    rw [plus _ _ (by omega), Nat.add_zero]

theorem compact_bounds (tag : UInt8) (tail rest : Bytes) (value : Nat)
    (parsed : VM.readCompact (tag::tail) = some (value,rest)) :
    0 < Wire.compactWidth value ∧ Wire.compactWidth value ≤ (tag::tail).length ∧ value < 2^64 := by
  have width := (Wire.CPolicyFrame.prefix_width tag tail rest value parsed).1
  rw [Wire.CPolicyFrame.compact_eq] at parsed
  by_cases fits : (Wire.CPolicyFrame.fieldWidth tag).toNat ≤ tail.length
  · simp [Wire.CPolicyFrame.parseCompact, guard, fits] at parsed
    refine ⟨by omega, by rw [List.length_cons]; omega, ?_⟩
    split at parsed <;> split at parsed <;>
      simp [failure, Alternative.failure] at parsed <;> rw [← parsed.1]
    · have := tag.toNat_lt
      omega
    · exact UInt64.toNat_lt _
  · simp [Wire.CPolicyFrame.parseCompact, guard, fits, failure, Alternative.failure] at parsed

/-- On success the output store contains the parsed value and the
cursor moves by exactly its canonical width. The returned suffix
starts at that new position. -/
theorem compact_success (r out data pos : Nat) (tag : UInt8) (tail rest : Bytes) (value : Nat)
    (parsed : VM.readCompact (tag::tail) = some (value,rest)) :
    let count := Wire.compactWidth value
    rest = (tag::tail).drop count ∧
    compactEvents r out data pos (tag::tail) =
      header r pos (tag::tail) ++ visit r data pos tag ++
        (if count = 1 then [] else
          .write 8 (r+16) (pos+count) :: payloadReads (data+(pos+1)) (tail.take (count-1))) ++
        [.write 8 out value] := by
  obtain ⟨size, suffix⟩ := Wire.CPolicyFrame.prefix_width tag tail rest value parsed
  dsimp only
  rw [size]
  refine ⟨by rw [Nat.add_comm 1, List.drop_succ_cons]; exact suffix, ?_⟩
  by_cases short : tag < 253
  · simp [VM.readCompact, short] at parsed
    simp [compactEvents, tailEvents, Wire.CPolicyFrame.fieldWidth, short, parsed.1]
  have n : (Wire.CPolicyFrame.fieldWidth tag).toNat = width (tag.toNat-253) := by
    rcases markers tag short with h | h | h <;> subst tag <;> decide
  have posWidth := (width_eq tag short).2.2.1
  rw [read_long _ _ short] at parsed
  dsimp only at parsed
  have ⟨fits, store⟩ : width (tag.toNat-253) ≤ tail.length ∧
      VM.littleEndian (tail.take (width (tag.toNat-253))) = value := by
    split at parsed
    · rename_i enough
      split at parsed
      · exact ⟨enough, (Prod.mk.inj (Option.some.inj parsed)).1⟩
      · cases parsed
    · cases parsed
  simp [compactEvents, tailEvents, short, n, fits, store, Nat.ne_of_gt posWidth, Nat.add_assoc]

end RegScript.RVReader
