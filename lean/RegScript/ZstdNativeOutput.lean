import RegScript.ZstdPages
import RegScript.ZstdPrimitives
import RegScript.CSourceComparison
import RegScript.Zstd

/-! Native output loops. At position p the installed owners are
determined by the tape and the number of page arrivals, including
the arrival at p itself. A failed fragment discards its whole output. -/
namespace RegScript.Zstd.Native

open FourHNative (Memory history)
open ZstdMatch (copyPieces pagePieces pieceLength piece_bounds)

private structure SlotLookup where
  direct : CSource.Comparison
  width : Nat
  divisor : Nat
  loadMask : Nat
  wide : CSource.Comparison
  threshold : Nat
  shiftMask : Nat
  resultMask : Nat
  deriving Lean.ToExpr

private def SlotLookup.render (k : SlotLookup) := String.intercalate "\n" [
  "static unsigned int page_slot(const Output *out, unsigned int page) {",
  s!"    if (page {k.direct.symbol} SLOTS)",
  "        return page;",
  s!"    unsigned int bit = (page - SLOTS) * {k.width};",
  s!"    const uint8_t *p = out->tape + bit / {k.divisor};",
  s!"    unsigned int word = (bit & {k.loadMask}) {k.wide.symbol} {k.threshold} ? le16(p) : *p;",
  s!"    return (word >> (bit & {k.shiftMask})) & {k.resultMask};",
  "}"]

local elab "slotLookup!" : term => do
  let body ← clangZ16 "page_slot" (← Lean.getFileName)
  let ([width, divisor, load, threshold, shift, result], [direct, wide]) :=
      CSource.scalarFields body | throwError "unsupported page_slot body"
  let k : SlotLookup := ⟨direct, width, divisor, load, wide, threshold, shift, result⟩
  unless k.render == body do throwError "unsupported page_slot body"
  return Lean.toExpr k

private def lookup : SlotLookup := slotLookup!

private theorem page_slot_source : z16Function! "page_slot" = lookup.render := by decide +kernel

theorem destination_source : z16Function! "destination" =
"static uint8_t *destination(Output *out) {
    if (out->pos % PAGE == 0) {
        unsigned int page = out->pos / PAGE;
        unsigned int slot = page_slot(out, page);
        out->owner[slot] = (uint16_t)page;
        out->current = out->base + slot * PAGE;
    }
    return out->current + out->pos % PAGE;
}" := rfl

theorem advance_source : z16Function! "advance" =
"static void advance(Output *out, unsigned int n) {
    unsigned int start = out->pos & \x7e(PAGE - 1U);
    out->pos += n;
    if (out->visit && (out->pos % PAGE == 0 || out->pos == out->size)) {
        out->visit(out->arg, start, out->current, out->pos - start);
    }
}" := rfl

theorem emit_literals_source : z16Function! "emit_literals" =
"static _Bool emit_literals(const Frame *f, Output *out, Literals *lit, unsigned int length) {
    if (!length)
        return 1;
    if (!out->tape) {
        uint8_t *dst = out->base + out->pos;
        out->pos += length;
        return copy_literals(f, lit, dst, length);
    }
    while (length)
        {
            unsigned int n = smaller(length, PAGE - out->pos % PAGE);
            if (!copy_literals(f, lit, destination(out), n))
                return 0;
            advance(out, n);
            length -= n;
        }
    return 1;
}" := rfl

theorem emit_paged_match_source : z16Function! "emit_paged_match" =
"static _Bool emit_paged_match(Output *out, unsigned int distance, unsigned int length) {
    if (!distance || distance > out->pos || distance > P2_WINDOW)
        return 0;
    while (length)
        {
            uint8_t *dst = destination(out);
            unsigned int source = out->pos - distance;
            unsigned int slot = page_slot(out, source / PAGE);
            if (out->owner[slot] != source / PAGE)
                return 0;
            if (out->last_use)
                out->last_use[source / PAGE] = (uint16_t)(out->pos / PAGE);
            unsigned int n = smaller(length, PAGE - out->pos % PAGE);
            n = smaller(n, PAGE - source % PAGE);
            copy_match(dst, out->base + slot * PAGE + source % PAGE, distance, n);
            advance(out, n);
            length -= n;
        }
    return 1;
}" := rfl

private def SlotLookup.bit (k : SlotLookup) (i : Nat) := (i - slots) * k.width

private def SlotLookup.wideRead (k : SlotLookup) (bit : Nat) :=
  k.wide.test (bit &&& k.loadMask) k.threshold

def slotAt (tape : ByteArray) (i : Nat) :=
  if lookup.direct.test i slots then i else
    let bit := lookup.bit i
    let p := bit / lookup.divisor
    let word := if lookup.wideRead bit then le16 (byteAt tape p) (byteAt tape (p+1))
                else byteAt tape p
    (word >>> (bit &&& lookup.shiftMask)) &&& lookup.resultMask

theorem slotAt_eq (tape : ByteArray) : slotAt tape = pageSlot wordRead tape := by
  funext i
  simp only [slotAt, pageSlot, wordRead, SlotLookup.bit, SlotLookup.wideRead, lookup, slots]
  simp only [CSource.Comparison.test, decide_eq_true_eq]
  change (if i < 64 then _ else _) = _
  split
  · rfl
  · let b := (i - 64) * 6
    have mask : b &&& 7 = b % 8 := Nat.and_two_pow_sub_one_eq_mod b 3
    change ((if b &&& 7 > 2 then le16 (byteAt tape (b/8)) (byteAt tape (b/8+1)) else byteAt tape (b/8)) >>> (b &&& 7)) &&& 63 =
      little tape (b / 8) ((b % 8 + 6 + 7) / 8) >>> (b % 8) % 2^6
    rw [mask, show 63 = 2^6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    split
    · rw [show (b % 8 + 6 + 7) / 8 = 2 by omega, le16_eq (show byteAt tape (b/8) < 256 from UInt8.toNat_lt _)]
      simp [little]
    · rw [show (b % 8 + 6 + 7) / 8 = 1 by omega]
      simp [little]

/-- Equality of slot numbers alone cannot rule out an extra byte load
whose high bits are discarded. Check the actual branch and address. -/
theorem slot_load_bounds {body physical h i} (ok : admit body physical = some h)
    (present : i * page < h.size) (read : lookup.direct.test i slots = false) :
    let bit := lookup.bit i
    bit < 2^32 ∧ bit &&& lookup.shiftMask < 32 ∧
      bit / lookup.divisor + (if lookup.wideRead bit then 2 else 1) ≤ h.tape.length := by
  have size := (prefix_bounds ok).2.1
  simp only [lookup, slots, page, SlotLookup.bit, SlotLookup.wideRead] at read present ⊢
  simp only [CSource.Comparison.test, decide_eq_true_eq, decide_eq_false_iff_not] at read ⊢
  have room := slot_read ok (page := i) (by omega) present
  rw [show (7 : Nat) = 2^3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨by omega, by omega, room⟩

private def piece (p d n : Nat) :=
  smaller (smaller n (page - p % page)) (page - (p - d) % page)

private theorem piece_eq (p d n : Nat) : piece p d n = pieceLength p d n := by
  rw [piece, smaller_eq, smaller_eq]
  rfl

private def installed (slot : Nat → Nat) (p d : Nat) : Bool :=
  let src := (p-d) / page
  owner slot (slot src) (p / page + 1) == some src

private theorem installed_eq (slot : Nat → Nat) (p d : Nat) :
    installed slot p d = available slot p d := by
  apply Bool.eq_iff_iff.mpr
  simp only [installed, beq_iff_eq, available_iff_owner]
  rfl

/-- Assignment of the destination owner precedes the source check.
The fragment is copied before considering the next source. -/
def emitMatch (slot : Nat → Nat) (m : Memory) (p d n : Nat) : Option Memory :=
  if _more : 0 < n then do
    guard (installed slot p d)
    let k := piece p d n
    emitMatch slot (ZstdCopy.copy m p d k) (p+k) d (n-k)
  else some m
termination_by n
decreasing_by
  rw [piece_eq]
  have := (piece_bounds (p := p) (d := d) _more).1
  omega

theorem emitMatch_eq (slot : Nat → Nat) (m : Memory) (p d n : Nat) :
    emitMatch slot m p d n =
      (do let ns := pagePieces p d n
          guard (checkPieces slot p d ns)
          return copyPieces ZstdCopy.copy m p d ns) := by
  induction n using Nat.strongRecOn generalizing p m with
  | ind n ih =>
    rw [emitMatch, pagePieces]
    by_cases more : 0 < n
    · have := (piece_bounds (p := p) (d := d) more).1
      simp only [dif_pos more, checkPieces, copyPieces, installed_eq, piece_eq]
      rw [ih _ (by omega)]
      cases e : available slot p d <;> simp [guard] <;> rfl
    · simp [more, checkPieces, copyPieces, guard]

def ownerCopy : Copier := fun pages out d n => do
  guard (guarded pages out d n)
  let p := out.size
  let m := memory out
  let final ← match pages with
    | none => pure (ZstdCopy.copy m p d n)
    | some slot => emitMatch slot m p d n
  return (history final (p+n)).reverse.toArray

theorem ownerCopy_eq : ownerCopy = bulkCopy := by
  funext pages out d n
  cases pages with
  | none => rfl
  | some slot =>
    unfold ownerCopy bulkCopy
    simp only [emitMatch_eq, bind, Option.bind_assoc]

private def chunk (pos n : Nat) := smaller n (page - pos % page)

private theorem chunk_bounds (pos n : Nat) (posN : 0 < n) :
    0 < chunk pos n ∧ chunk pos n ≤ n ∧ pos % page + chunk pos n ≤ page := by
  rw [chunk, smaller_eq]
  unfold page
  omega

/-- The paged literal path never asks a copy to cross a destination
boundary. The literal cursor may itself cross a stream boundary. -/
def emit (out lit : Bytes) (i n : Nat) : Bytes :=
  if _more : 0 < n then
    let k := chunk out.size n
    emit (out ++ lit.extract i (i+k)) lit (i+k) (n-k)
  else out
termination_by n
decreasing_by
  have := (chunk_bounds out.size n _more).1
  omega

theorem emit_eq (out lit : Bytes) (i n : Nat) :
    emit out lit i n = out ++ lit.extract i (i+n) := by
  induction n using Nat.strongRecOn generalizing out i with
  | ind n ih =>
    rw [emit]
    split
    · rename_i pos
      have ⟨nz, le, _⟩ := chunk_bounds out.size n pos
      dsimp only
      rw [ih _ (by omega), Array.append_assoc, Array.extract_append_extract,
        Nat.min_eq_left (by omega), Nat.max_eq_right (by omega),
        show i + chunk out.size n + (n - chunk out.size n) = i+n by omega]
    · simp [show n = 0 by omega, Nat.min_le_left]

theorem emit_all (out lit : Bytes) : emit out lit 0 lit.size = out ++ lit := by
  simp [emit_eq]

end RegScript.Zstd.Native
