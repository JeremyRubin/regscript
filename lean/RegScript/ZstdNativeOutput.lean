import RegScript.ZstdPhysical
import RegScript.OutputTrees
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

open RestrictedC

set_option maxRecDepth 4096 in
theorem destination_source :
    cTree! "../p2mr-program-compression/z16.c" "destination" ["-D_FORTIFY_SOURCE=0"] =
      destinationProgram.tree := rfl

set_option maxRecDepth 4096 in
theorem advance_source :
    ∃ narrow, cTree! "../p2mr-program-compression/z16.c" "advance" ["-D_FORTIFY_SOURCE=0"] =
      advanceProgram.tree narrow := by
  first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩

set_option maxRecDepth 4096 in
theorem emit_literals_source :
    cTree! "../p2mr-program-compression/z16.c" "emit_literals" ["-D_FORTIFY_SOURCE=0"] =
      literalEnd.literalTree := rfl

set_option maxRecDepth 4096 in
theorem emit_paged_match_source :
    cTree! "../p2mr-program-compression/z16.c" "emit_paged_match" ["-D_FORTIFY_SOURCE=0"] =
      pagedMatch.tree := rfl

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

/-- At a page boundary the current pointer may still refer to the
previous page. The first destination replaces it before use. -/
theorem destination_address (slot : Nat → Nat) (pos current : Nat)
    (carried : pos % page ≠ 0 → current = slot (pos / page) * page) :
    destinationProgram.address page pos current slot = Physical.address slot pos := by
  change (if pos % page = 0 then slot (pos / page) * page else current) + pos % page = _
  split
  · rfl
  · rename_i h
    rw [carried h]
    rfl

theorem advance_start (pos : UInt32) :
    advanceProgram.start page pos = pos.toNat / page * page := by
  change (pos &&& ~~~(2048 - 1 : UInt32)).toNat = pos.toNat / 2^11 * 2^11
  rw [UInt32.toNat_and, show (~~~(2048 - 1 : UInt32)).toNat = (2^21 - 1) <<< 11 from rfl,
    ← Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]
  by_cases low : i < 11
  · simp [Nat.not_le.mpr low]
  have hi : 11 ≤ i := by omega
  rw [Nat.add_sub_of_le hi]
  by_cases high : 32 ≤ i
  · have empty : pos.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le (UInt32.toNat_lt pos) (Nat.pow_le_pow_right (by decide) high)
    simp [Nat.testBit_lt_two_pow empty]
  · simp [hi, show i - 11 < 21 by omega]

/-- Executing the callback guard reports the whole completed span, even
if it took many fragments to reach the boundary or the end of output. -/
theorem advance_visit (slot : Nat → Nat) (initial bytes : Memory) (pos : UInt32)
    (n size start count : Nat) (enabled : Bool)
    (positive : 0 < n) (fits : pos.toNat % page + n ≤ page) (space : pos.toNat + n ≤ size)
    (visit : advanceProgram.visit page pos n size enabled = some (start, count)) :
    let memory := Physical.replay slot initial bytes (pos.toNat + n)
    count = min page (size - start) ∧
    (List.range count).map (fun i => memory (slot (pos.toNat / page) * page + i)) =
      (List.range count).map (fun i => bytes (start + i)) := by
  simp only [AdvanceProgram.visit, advance_start] at visit
  split at visit
  · rename_i done
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at done
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj visit)
    exact Physical.advance slot initial bytes positive fits space done.2
  · contradiction

private def piece (p d n : Nat) := pagedMatch.length page p d n

private theorem piece_eq (p d n : Nat) : piece p d n = pieceLength p d n := by
  change smaller (smaller n (page - p % page)) (page - (p - d) % page) = _
  rw [smaller_eq, smaller_eq]
  rfl

/-- One last-use write covers every pair of pages in this fragment. -/
theorem record_eq {p d n i : Nat} (backed : d ≤ p)
    (within : i < pagedMatch.length page p d n) :
    pagedMatch.record page p d = ((p + i - d) / page, (p + i) / page) := by
  change i < piece p d n at within
  rw [piece_eq, pieceLength] at within
  change ((p - d) / 2048, p / 2048) = ((p + i - d) / 2048, (p + i) / 2048)
  congr 1 <;> omega

private def before (slot : Nat → Nat) (pos s : Nat) :=
  owner slot s ((pos + page - 1) / page)

private theorem install_eq (slot : Nat → Nat) (pos : Nat) :
    destinationProgram.install page pos slot (before slot pos) =
      fun s => owner slot s (pos / page + 1) := by
  funext s
  simp only [DestinationProgram.install, destinationProgram, before, page]
  by_cases boundary : pos % 2048 = 0
  · rw [show (pos + 2048 - 1) / 2048 = pos / 2048 by omega, owner]
    simp [boundary]
  · rw [show (pos + 2048 - 1) / 2048 = pos / 2048 + 1 by omega]
    simp [boundary]

private def installed (slot : Nat → Nat) (p d : Nat) : Bool :=
  pagedMatch.check page p d slot (destinationProgram.install page p slot (before slot p))

private theorem installed_eq (slot : Nat → Nat) (p d : Nat) :
    installed slot p d = available slot p d := by
  apply Bool.eq_iff_iff.mpr
  simp only [installed, install_eq, PagedMatchProgram.check, beq_iff_eq, available_iff_owner]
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

private def chunk (pos n : Nat) := literalEnd.clip page pos 0 n

private theorem chunk_bounds (pos n : Nat) (posN : 0 < n) :
    0 < chunk pos n ∧ chunk pos n ≤ n ∧ pos % page + chunk pos n ≤ page := by
  have step : chunk pos n = smaller n (page - pos % page) := rfl
  rw [step, smaller_eq]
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
