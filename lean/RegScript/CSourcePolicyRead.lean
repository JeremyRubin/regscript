import RegScript.CSourceReaderCore
import RegScript.CSourceReleaseFrame

namespace RegScript.CSource.PolicyRead
open Wire ReleaseFrame

private structure CompactCode where
  marker : Nat
  widthBase : Nat
  stride : Nat
  longLower : Nat

private def CompactCode.render (c : CompactCode) (lit64 : String → String) : String :=
  String.intercalate "\n" [
    "_Bool rs_compact(Reader *r, uint64_t *out) {", "    uint8_t marker;",
    "    if (!rs_byte(r, &marker))", "        return 0;", s!"    if (marker < {c.marker}) \{",
    "        *out = marker;", "        return 1;", "    }",
    s!"    unsigned int width = {c.widthBase}U << (marker - {c.marker});",
    "    RsSpan payload;", "    if (!rs_take(r, width, &payload))", "        return 0;",
    "    uint64_t value = 0;", "    for (unsigned int i = 0; i < width; ++i)",
    s!"        value |= (uint64_t)payload.data[i] << ({c.stride} * i);", "    *out = value;",
    "    return value >= (width == 2 ? 253U : width == 4 ? " ++ lit64 (toString c.longLower) ++
      " : " ++ lit64 "1" ++ " << 32);", "}"]

/-- The standard library may spell UINT64_C with UL or ULL, with optional
parentheses around the literal. Both types implement the comparison here. -/
private structure CompactBody (src : String) where
  code : CompactCode
  source : ["UL", "ULL"].any (fun suffix => [true, false].any fun parens =>
    src == code.render (fun n => if parens then "(" ++ n ++ suffix ++ ")" else n ++ suffix)) = true

private def imported : CompactBody (cMemoryFunction! "rs_compact") :=
  ⟨⟨253, 2, 8, 65536⟩, by decide +kernel⟩

private def readWidth (b : UInt8) := imported.code.widthBase <<< (b.toNat - imported.code.marker)
private def lower (w : Nat) := if w = 2 then 253 else if w = 4 then imported.code.longLower else 1 <<< 32

/-- The C loop from low address to high address, with a 64-bit accumulator. -/
private def accumulate (i value : Nat) : Bytes → Nat
  | [] => value
  | b :: bs =>
    accumulate (i+1) ((value ||| b.toNat <<< (imported.code.stride * i)) % 2^64) bs

private theorem shift_scale (i : Nat) : 2 ^ (8*i) = 256^i := by
  rw [Nat.pow_mul]

private theorem accumulate_eq (bs : Bytes) (i value : Nat)
    (room : i + bs.length ≤ 8) (small : value < 256^i) :
    accumulate i value bs = value + 256^i * VM.littleEndian bs := by
  induction bs generalizing i value with
  | nil => simp [accumulate, VM.littleEndian]
  | cons b bs ih =>
    have bv := b.toNat_lt
    have shift : (value ||| b.toNat <<< (8*i)) = value + 256^i * b.toNat := by
      rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by simpa [shift_scale] using small),
        Nat.shiftLeft_eq, shift_scale, Nat.add_comm, Nat.mul_comm]
    have bound : value + 256^i * b.toNat < 256^(i+1) := by
      have add := Nat.add_lt_add_right small (256^i * b.toNat)
      have mul := Nat.mul_le_mul_left (256^i) (show b.toNat + 1 ≤ 256 by omega)
      rw [Nat.mul_add, Nat.mul_one] at mul
      rw [Nat.pow_succ]
      omega
    have lim : value + 256^i * b.toNat < 2^64 :=
      Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (n := 256) (by decide) (by simp at room; omega : i+1 ≤ 8))
    change accumulate (i+1) ((value ||| b.toNat <<< (8*i)) % 2^64) bs = _
    rw [shift, Nat.mod_eq_of_lt lim, ih _ _ (by simp at room; omega) bound]
    simp [VM.littleEndian, Nat.mul_add, Nat.pow_succ, Nat.mul_assoc, Nat.add_assoc]

private theorem skip_skip (r : Reader) (m n : Nat) :
    (r.skip m).skip n = r.skip (m+n) := by simp [Reader.skip, Nat.add_assoc]

theorem byte_step {r : Reader} {memory : Bytes} {sizeMax : Nat} (h : r.Live memory sizeMax) :
    Reader.byte? memory r = (r.unread memory).head?.map (fun b => (b, r.skip 1)) := by
  have steps {v : UInt8} {s : Reader} (read : Reader.byte? memory r = some (v,s)) : s = r.skip 1 := by
    unfold Reader.byte? Reader.load at read
    split at read
    · change none = some (v,s) at read
      contradiction
    · simp_all +zetaDelta [Option.bind_eq_bind, Option.bind_eq_some_iff]
      grind
  have spec := Reader.byte_spec h
  cases xs : r.unread memory with
  | nil =>
    rw [xs] at spec
    cases e : Reader.byte? memory r with
    | none => rfl
    | some p => rw [e] at spec; cases spec
  | cons b bs =>
    rw [xs] at spec
    cases e : Reader.byte? memory r with
    | none => rw [e] at spec; cases spec
    | some p =>
      obtain ⟨v,s⟩ := p
      rw [e] at spec
      cases spec with
      | some pair => exact congrArg some (Prod.ext pair.1 (steps e))

private theorem take_step (r : Reader) (n : Nat) :
    Reader.take? n r = if n ≤ r.len - r.pos then some (r.skip n) else none := by
  by_cases h : n ≤ r.len - r.pos <;> simp [Reader.take?, Reader.take_eq, h]

/-- Obtain the bytes through the nonnull RsSpan output of rs_take. -/
def payload (r : Reader) (memory : Bytes) (width : Nat) : Option (Bytes × Reader) := do
  let (ok, next, span) := Reader.take width r (some ⟨none, 0⟩)
  guard ok
  let slice ← span
  return ((memory.drop (slice.data.getD 0)).take slice.len, next)

theorem payload_step {r : Reader} {memory : Bytes} {sizeMax : Nat} (h : r.Live memory sizeMax)
    (w : Nat) : payload r memory w = if w ≤ (r.unread memory).length then
      some ((r.unread memory).take w, r.skip w) else none := by
  rw [Reader.unread_length h]
  by_cases fit : w ≤ r.len - r.pos <;> simp [payload, Reader.take_eq, fit, guard,
    Reader.borrowed_bytes h, Option.bind_eq_bind, failure, Alternative.failure]

/-- At the scanner's boolean interface failed CompactSize reads are terminal.
The returned physical reader records the entire prefix on success. -/
def compact? (memory : Bytes) (r : Reader) : Option (Nat × Reader) := do
  let (tag, afterTag) ← Reader.byte? memory r
  if tag.toNat < imported.code.marker then return (tag.toNat, afterTag)
  let width := readWidth tag
  let (bytes, next) ← payload afterTag memory width
  let n := accumulate 0 0 bytes
  guard (lower width ≤ n)
  return (n, next)

private theorem widths (tag : UInt8) (large : ¬ tag < 253) :
    readWidth tag = (CPolicyFrame.fieldWidth tag).toNat ∧ readWidth tag ≤ 8 ∧
      lower (readWidth tag) = (if tag = 253 then 253 else if tag = 254 then 65536 else 4294967296) := by
  have table : ∀ i : Fin 256, ¬ i.val.toUInt8 < 253 →
      readWidth i.val.toUInt8 = (CPolicyFrame.fieldWidth i.val.toUInt8).toNat ∧
      readWidth i.val.toUInt8 ≤ 8 ∧ lower (readWidth i.val.toUInt8) =
        (if i.val.toUInt8 = 253 then 253 else if i.val.toUInt8 = 254 then 65536 else 4294967296) := by
    decide +kernel
  simpa using table ⟨tag.toNat, tag.toNat_lt⟩ (by simpa using large)

private theorem read_long (tag : UInt8) (tail : Bytes) (large : ¬tag < 253) :
    VM.readCompact (tag :: tail) = if readWidth tag ≤ tail.length then
      (if lower (readWidth tag) ≤ VM.littleEndian (tail.take (readWidth tag)) then
        some (VM.littleEndian (tail.take (readWidth tag)), tail.drop (readWidth tag)) else none)
      else none := by
  obtain ⟨eqWidth, _, threshold⟩ := widths tag large
  rw [threshold, eqWidth]
  have short (k : Nat) : min k tail.length = k ↔ k ≤ tail.length := by omega
  by_cases two : tag = 253 <;> by_cases four : tag = 254 <;>
    simp [CPolicyFrame.fieldWidth, VM.readCompact, large, two, four, guard, failure,
      Alternative.failure, short] <;>
    (split <;> simp_all) <;> (split <;> simp_all)

/-- All encodings, including absent, truncated, and noncanonical fields.
A successful read advances by exactly the canonical encoding length. -/
theorem compact_step {r : Reader} {memory : Bytes} {sizeMax : Nat} (h : r.Live memory sizeMax) :
    compact? memory r = (VM.readCompact (r.unread memory)).map fun p =>
      (p.1, r.skip (compactWidth p.1)) := by
  unfold compact?
  rw [byte_step h]
  cases xs : r.unread memory with
  | nil => rfl
  | cons tag tail =>
    have len := Reader.unread_length h
    rw [xs] at len
    have after := Reader.skip_live h (n := 1) (by simp at len; omega)
    have tailEq : (r.skip 1).unread memory = tail := by rw [Reader.unread_skip, xs]; rfl
    let width := (CPolicyFrame.fieldWidth tag).toNat
    have same : (VM.readCompact (tag :: tail)).map (fun p => (p.1, r.skip (compactWidth p.1))) =
        (VM.readCompact (tag :: tail)).map (fun p => (p.1, r.skip (1+width))) := by
      cases decoded : VM.readCompact (tag :: tail) with
      | none => rfl
      | some p =>
        obtain ⟨n,rest⟩ := p
        simp [(CPolicyFrame.prefix_width tag tail rest n decoded).1, width]
    rw [same]
    simp only [List.head?_cons, Option.map_some]
    change (if tag.toNat < 253 then _ else _) = _
    by_cases tiny : tag < 253
    · have lt : tag.toNat < 253 := UInt8.lt_iff_toNat_lt.mp tiny
      simp [VM.readCompact, tiny, lt, width, CPolicyFrame.fieldWidth]
    · have ge : ¬ tag.toNat < 253 := fun lt => tiny (UInt8.lt_iff_toNat_lt.mpr lt)
      simp only [ge, ↓reduceIte, payload_step after, tailEq]
      obtain ⟨eqWidth, limit, threshold⟩ := widths tag tiny
      have fld : (tail.take (readWidth tag)).length ≤ 8 := Nat.le_trans (List.length_take_le _ _) limit
      have digits := accumulate_eq (tail.take (readWidth tag)) 0 0 (by simpa only [Nat.zero_add] using fld) (by decide)
      simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul] at digits
      rw [read_long tag tail tiny]
      have joined : (r.skip 1).skip (readWidth tag) = r.skip (1+width) := by rw [skip_skip, eqWidth]
      by_cases fits : readWidth tag ≤ tail.length <;>
        by_cases canon : lower (readWidth tag) ≤ VM.littleEndian (tail.take (readWidth tag)) <;>
        simp [fits, digits, canon, guard, failure, Alternative.failure, joined]

private def save : Nat := cEnumValue! "SIGSITE_SAVE"

private structure LiteralGuard (src : String) where
  inclusive : Bool
  source : src = "static _Bool skip_literal(Reader *r, uint64_t len) {\n    return len " ++
    (if inclusive then "<=" else "<") ++
    " r->bytes.len - r->pos && rs_take(r, (size_t)len, ((void *)0));\n}"

private def literalGuard : LiteralGuard (cFunction! "skip_literal") := ⟨true, by decide +kernel⟩

/-- The comparison precedes the size_t cast. Its successful branch fits in
the remaining representable reader length on both size_t ABIs. -/
private def skipLiteral (n : Nat) (r : Reader) :=
  if (if literalGuard.inclusive then n ≤ r.len - r.pos else n < r.len - r.pos) then
    Reader.take? n r else none

private theorem skipLiteral_eq (n : Nat) (r : Reader) : skipLiteral n r = Reader.take? n r := by
  by_cases fits : n ≤ r.len - r.pos <;> simp [skipLiteral, literalGuard, take_step, fits]

inductive Outcome where
  | complete (next : Reader)
  | marker (next : Reader)

/-- Execute the selected scan_policy branch. Rejection terminates the caller,
so a rejected reader and temporary outputs are unobserved. -/
def scan (kind : UInt8) (memory : Bytes) (r : Reader) : Option Outcome :=
  match (scanPolicyFormat kind).toNat with
  | 4 => (compact? memory r).bind fun (n, cursor) => (skipLiteral n cursor).map .complete
  | 6 => (Reader.byte? memory r).bind fun (width, cursor) =>
    if width != 0 then (Reader.take? (6*width.toNat) cursor).map .complete
    else (compact? memory cursor).map fun (id, next) => if id ≤ 1 then .complete next else .marker next
  | 7 => (Reader.byte? memory r).bind fun (sel, cursor) =>
    if sel.toNat != save then some (.complete cursor) else (Reader.take? 1 cursor).map .complete
  | 8 => some (.marker r)
  | n => (Reader.take? n r).map .complete

def observed (kind : UInt8) (memory : Bytes) (r : Reader) : Outcome → Frame
  | .complete next => .op (kind :: (r.unread memory).take (next.pos - r.pos)) (next.unread memory)
  | .marker _ => .success

private theorem completed (kind : UInt8) (r : Reader) (memory : Bytes) (n : Nat) :
    observed kind memory r (.complete (r.skip n)) =
      .op (kind :: (r.unread memory).take n) ((r.unread memory).drop n) := by
  simp only [observed, Reader.unread_skip]
  simp [Reader.skip]

private theorem complete_fixed {r : Reader} {memory : Bytes}
    (kind : UInt8) (n : Nat) (room : n ≤ (r.unread memory).length) :
    some (observed kind memory r (.complete (r.skip n))) = fixed (1+n) (kind :: r.unread memory) := by
  simp [completed, CPolicyFrame.fixed_prefix, Nat.add_comm 1, room]

private theorem take_fixed {r : Reader} {memory : Bytes} {sizeMax : Nat} (h : r.Live memory sizeMax)
    (kind : UInt8) (k n : Nat) (room : k ≤ (r.unread memory).length) :
    ((Reader.take? n (r.skip k)).map Outcome.complete).map (observed kind memory r) =
      fixed (1+(k+n)) (kind :: r.unread memory) := by
  have len := Reader.unread_length h
  have cursor := h.cursor
  by_cases fits : k+n ≤ (r.unread memory).length
  · have remain : n ≤ (r.skip k).len - (r.skip k).pos := by simp [Reader.skip]; omega
    simp only [take_step, remain, ↓reduceIte, Option.map_some, skip_skip]
    exact complete_fixed kind _ fits
  · have short : ¬n ≤ (r.skip k).len - (r.skip k).pos := by simp [Reader.skip]; omega
    simp [take_step, short, CPolicyFrame.fixed_prefix, Nat.add_comm 1, fits]

theorem compact_room {args rest : Bytes} {n : Nat} (parsed : VM.readCompact args = some (n, rest)) :
    compactWidth n ≤ args.length := by
  cases args with
  | nil => contradiction
  | cons tag tail =>
    rw [(CPolicyFrame.prefix_width _ _ _ _ parsed).1]
    rw [CPolicyFrame.compact_eq] at parsed
    unfold CPolicyFrame.parseCompact at parsed
    by_cases ok : (CPolicyFrame.fieldWidth tag).toNat ≤ tail.length
    · simp; omega
    · simp [ok, guard, failure, Alternative.failure] at parsed

private theorem literal_frame {r : Reader} {memory : Bytes} {sizeMax : Nat} (h : r.Live memory sizeMax)
    (kind : UInt8) (shape : (scanPolicyFormat kind).toNat = 4) :
    (scan kind memory r).map (observed kind memory r) = CPolicyFrame.framed 4 kind (r.unread memory) := by
  simp only [scan, shape, CPolicyFrame.framed, compact_step h]
  cases parse : VM.readCompact (r.unread memory) with
  | none => rfl
  | some p =>
    obtain ⟨n, tail⟩ := p
    simp only [Option.map_some, Option.bind_some, Option.bind_eq_bind, skipLiteral_eq]
    simpa only [Nat.add_assoc] using take_fixed h kind _ n (compact_room parse)

private theorem site_frame {r : Reader} {memory : Bytes} {sizeMax : Nat} (h : r.Live memory sizeMax)
    (kind : UInt8) (shape : (scanPolicyFormat kind).toNat = 7) :
    (scan kind memory r).map (observed kind memory r) = CPolicyFrame.framed 7 kind (r.unread memory) := by
  simp only [scan, shape, CPolicyFrame.framed, byte_step h]
  cases wire : r.unread memory with
  | nil => rfl
  | cons sel tail =>
    have one : 1 ≤ (r.unread memory).length := by simp [wire]
    by_cases saved : sel = 0xfe
    · subst sel
      simpa [wire, save] using take_fixed h kind 1 1 one
    · have ne : sel.toNat ≠ save := fun eq => saved (UInt8.toNat.inj eq)
      simpa [wire, saved, ne] using complete_fixed kind 1 one

private theorem curve_frame {r : Reader} {memory : Bytes} {sizeMax : Nat} (h : r.Live memory sizeMax)
    (kind : UInt8) (shape : (scanPolicyFormat kind).toNat = 6) :
    (scan kind memory r).map (observed kind memory r) = CPolicyFrame.framed 6 kind (r.unread memory) := by
  simp only [scan, shape, CPolicyFrame.framed, byte_step h]
  cases wire : r.unread memory with
  | nil => rfl
  | cons width tail =>
    have one : 1 ≤ (r.unread memory).length := by simp [wire]
    by_cases zero : width = 0
    · subst width
      have live := Reader.skip_live h (n := 1) (by rwa [← Reader.unread_length h])
      have rest : (r.skip 1).unread memory = tail := by rw [Reader.unread_skip, wire]; rfl
      simp [compact_step live, rest, Option.bind_eq_bind]
      cases parse : VM.readCompact tail with
      | none => rfl
      | some p =>
        obtain ⟨id, bs⟩ := p
        by_cases known : id ≤ 1
        · have room : 1 + compactWidth id ≤ (r.unread memory).length := by
            have := compact_room parse
            simp [wire]; omega
          simpa [wire, known, Nat.not_lt_of_ge known, skip_skip, ← Nat.add_assoc] using
            complete_fixed kind (1+compactWidth id) room
        · simp [known, Nat.lt_of_not_ge known, observed]
    · simpa [zero, wire, ← Nat.add_assoc] using take_fixed h kind 1 (6*width.toNat) one

/-- The variable-width ordinary scanner agrees on rejection, success-marker
classification, the consumed operand bytes, and the exact remaining suffix. -/
theorem variable_policy {r : Reader} {memory : Bytes} {sizeMax : Nat} (h : r.Live memory sizeMax)
    (kind : UInt8) (variableWidth : (scanPolicyFormat kind).toNat = 4 ∨
      (scanPolicyFormat kind).toNat = 6 ∨ (scanPolicyFormat kind).toNat = 7) :
    (scan kind memory r).map (observed kind memory r) =
      CPolicyFrame.framed (scanPolicyFormat kind).toNat kind (r.unread memory) := by
  rcases variableWidth with e | e | e
  · rw [e]; exact literal_frame h kind e
  · rw [e]; exact curve_frame h kind e
  · rw [e]; exact site_frame h kind e

/-- LOADCURVE's unknown built-in IDs return a success marker after consuming
the width byte and the complete canonical identifier. -/
theorem curve_marker {r : Reader} {memory : Bytes} {sizeMax : Nat} (h : r.Live memory sizeMax)
    (kind : UInt8) (shape : (scanPolicyFormat kind).toNat = 6) {tail rest : Bytes} {id : Nat}
    (wire : r.unread memory = 0 :: tail) (parse : VM.readCompact tail = some (id,rest)) (unknown : 1 < id) :
    scan kind memory r = some (.marker (r.skip (1 + compactWidth id))) := by
  have one : 1 ≤ r.len - r.pos := by rw [← Reader.unread_length h, wire]; simp
  have live := Reader.skip_live h one
  have suffix : (r.skip 1).unread memory = tail := by rw [Reader.unread_skip, wire]; rfl
  simp [scan, shape, byte_step h, wire, compact_step live, suffix, parse, Nat.not_le_of_gt unknown, skip_skip]

/-- This is the call made after the walker has dispatched IF separately and
checked the policy kind and destination. The result includes all terminal
classes of the ordinary policy switch and exact operand ranges on completion. -/
theorem ordinary_policy {r : Reader} {memory : Bytes} {sizeMax : Nat} (h : r.Live memory sizeMax)
    (kind : UInt8) :
    (scan kind memory r).map (observed kind memory r) =
      CPolicyFrame.framed (scanPolicyFormat kind).toNat kind (r.unread memory) := by
  let shape := (scanPolicyFormat kind).toNat
  have all : ∀ i : Fin 256, let k := (scanPolicyFormat i.val.toUInt8).toNat
      k < 4 ∨ k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by decide +kernel
  have range : shape < 4 ∨ shape = 4 ∨ shape = 6 ∨ shape = 7 ∨ shape = 8 := by
    simpa [shape] using all ⟨kind.toNat, kind.toNat_lt⟩
  rcases range with small | lit | curve | site | other
  · have group : shape = 0 ∨ shape = 1 ∨ shape = 2 ∨ shape = 3 := by omega
    have taken := take_fixed h kind 0 shape (Nat.zero_le _)
    have zero : r.skip 0 = r := by simp [Reader.skip]
    simp only [zero, Nat.zero_add] at taken
    rcases group with f | f | f | f <;>
      change (scanPolicyFormat kind).toNat = _ at f <;>
      simpa only [scan, shape, f, CPolicyFrame.framed] using taken
  · exact variable_policy h kind (.inl lit)
  · exact variable_policy h kind (.inr (.inl curve))
  · exact variable_policy h kind (.inr (.inr site))
  · change (scanPolicyFormat kind).toNat = 8 at other
    simp [scan, other, observed, CPolicyFrame.framed]

end RegScript.CSource.PolicyRead
