import RegScript.ZstdPages
import RegScript.ZstdPrimitives
import RegScript.ReaderTrees
import RegScript.Zstd

/-! Native output loops. At position p the installed owners are
determined by the tape and the number of page arrivals, including
the arrival at p itself. A failed fragment discards its whole output. -/
namespace RegScript.Zstd.Native

open FourHNative (Memory history)
open ZstdMatch (copyPieces pagePieces pieceLength piece_bounds)

theorem page_slot_source :
    cTree! "../p2mr-program-compression/z16.c" "page_slot" ["-D_FORTIFY_SOURCE=0"] =
      RestrictedC.pageSlot.tree := rfl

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

private def load (tape : ByteArray) (width : RestrictedC.Load) (p : Nat) :=
  match width with
  | .byte => byteAt tape p
  | .le16 => le16 (byteAt tape p) (byteAt tape (p+1))

def slotAt (tape : ByteArray) := RestrictedC.pageSlot.run slots (load tape)

theorem slotAt_eq (tape : ByteArray) : slotAt tape = pageSlot wordRead tape := by
  funext i
  simp only [slotAt, pageSlot, wordRead, RestrictedC.pageSlot, RestrictedC.SlotProgram.run,
    RestrictedC.SlotProgram.access, RestrictedC.Test.eval, RestrictedC.Scalar.eval, slots]
  simp only [RestrictedC.Comparison.test, decide_eq_true_eq]
  by_cases direct : i < 64
  · simp only [direct, if_true]
  · simp only [direct, if_false]
    let b := (i - 64) * 6
    have mask : b &&& 7 = b % 8 := Nat.and_two_pow_sub_one_eq_mod b 3
    change (load tape (if b &&& 7 > 2 then .le16 else .byte) (b/8) >>> (b &&& 7)) &&& 63 =
      little tape (b / 8) ((b % 8 + 6 + 7) / 8) >>> (b % 8) % 2^6
    rw [mask, show 63 = 2^6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    split <;> simp only [load]
    · rw [show (b % 8 + 6 + 7) / 8 = 2 by omega, le16_eq (show byteAt tape (b/8) < 256 from UInt8.toNat_lt _)]
      simp [little]
    · rw [show (b % 8 + 6 + 7) / 8 = 1 by omega]
      simp [little]

/-- Equality of slot numbers alone cannot rule out an extra byte load
whose high bits are discarded. Check the actual branch and address. -/
theorem slot_load_bounds {body physical h i} (ok : admit body physical = some h)
    (present : i * page < h.size) :
    match RestrictedC.pageSlot.access slots i with
    | .done n => n < slots
    | .read bit offset width =>
      bit < 2^32 ∧ bit &&& 7 < 32 ∧
        offset + (match width with | .le16 => 2 | .byte => 1) ≤ h.tape.length := by
  have size := (prefix_bounds ok).2.1
  simp only [page] at present
  simp only [RestrictedC.pageSlot, RestrictedC.SlotProgram.access, RestrictedC.Test.eval,
    RestrictedC.Scalar.eval, slots]
  simp only [RestrictedC.Comparison.test, decide_eq_true_eq]
  by_cases direct : i < 64
  · simp only [direct, if_true]
  · simp only [direct, if_false]
    have room := slot_read ok (page := i) (by omega) present
    rw [show (7 : Nat) = 2^3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    refine ⟨by omega, by omega, ?_⟩
    by_cases wide : (i - 64) * 6 % 8 > 2 <;> simp [wide] at room ⊢ <;> exact room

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
