import RegScript.EntryTrees
import RegScript.ZstdPrimitives
import RegScript.Zstd

/-! C checks the decoded size and tape before receiving storage. The
witness-size checks belong to the caller. Keep them separate here. -/
namespace RegScript.Zstd.Native

open WordEncoding (Byte unpackCompact readLE)

open RestrictedC

set_option maxRecDepth 8192 in
theorem read_prefix_source :
    ∃ narrow, cTree! "../p2mr-program-compression/z16.c" "read_prefix" ["-D_FORTIFY_SOURCE=0"] =
      prefixProgram.tree narrow := by
  first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩

set_option maxRecDepth 8192 in
theorem z16_size_source :
    ∃ narrow, cTree! "../p2mr-program-compression/z16.c" "z16_size" ["-D_FORTIFY_SOURCE=0"] =
      sizeQuery.tree narrow := by
  first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩

def extendedSize (form : ExtendedSize) (body : List Byte) : Option (Nat × List Byte) := do
  let (size, tail) ← match form.load, body with
    | .le16, a :: b :: rest => some (le16 a.toNat b.toNat, rest)
    | .le32, a :: b :: c :: d :: rest => some (le32 a.toNat b.toNat c.toNat d.toNat, rest)
    | _, _ => none
  guard (form.minimum ≤ size)
  return (size, tail)

def prefixLength (body : List Byte) : Option (Nat × List Byte) := do
  let tag :: rest := body | none
  guard (tag.toNat ≠ prefixProgram.forbidden)
  if tag.toNat < prefixProgram.marker then return (tag.toNat, rest)
  extendedSize (if tag.toNat = prefixProgram.marker then prefixProgram.short else prefixProgram.long) rest

private def compact (body : List Byte) : Option (Nat × List Byte) := do
  let tag ← body.head?
  let n := if tag < 253 then 1 else if tag = 253 then 3 else 5
  let val ← unpackCompact (body.take n)
  return (val.toNat, body.drop n)

private theorem load2 (a b : Byte) :
    (readLE [a,b]).toNat = le16 a.toNat b.toNat := by
  have small := a.isLt
  have := b.isLt
  rw [le16_eq small]
  simp [readLE, WordEncoding.readBE, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    BitVec.toNat_setWidth, BitVec.shiftLeft_eq']
  rw [Nat.mod_eq_of_lt (by omega : b.toNat < 18446744073709551616),
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : b.toNat <<< 8 < 18446744073709551616),
    Nat.mod_eq_of_lt (by omega : a.toNat < 18446744073709551616),
    ← Nat.shiftLeft_add_eq_or_of_lt small, Nat.shiftLeft_eq]
  omega

private theorem load4 (a b c d : Byte) :
    (readLE [a,b,c,d]).toNat = le32 a.toNat b.toNat c.toNat d.toNat := by
  rw [WordEncoding.load32, BitVec.toNat_setWidth, le32_eq a.isLt b.isLt c.isLt]
  simp only [BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt a.isLt,
    ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, ← Nat.shiftLeft_add_eq_or_of_lt c.isLt]
  simp only [Nat.shiftLeft_eq]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  omega

private theorem length_eq : prefixLength = compact := by
  funext body
  cases body with
  | nil => rfl
  | cons tag rest =>
    have bound := tag.isLt
    by_cases short : tag.toNat < 253
    · simp [prefixLength, compact, prefixProgram, guard, short, unpackCompact, BitVec.lt_def,
        show tag.toNat ≠ 255 by omega]
      omega
    have eq : tag = 253 ∨ tag = 254 ∨ tag = 255 := by
      simp only [← BitVec.toNat_inj]
      change tag.toNat = 253 ∨ tag.toNat = 254 ∨ tag.toNat = 255
      omega
    rcases eq with rfl | rfl | rfl
    · match rest with
      | a :: b :: bs =>
        simp [prefixLength, extendedSize, prefixProgram, compact, unpackCompact, guard, BitVec.le_def, load2]
        split <;> simp [load2] <;> rfl
      | [_] => rfl
      | [] => rfl
    · match rest with
      | a :: b :: c :: d :: bs =>
        simp [prefixLength, extendedSize, prefixProgram, compact, unpackCompact, guard, BitVec.lt_def, load4, ← Nat.succ_le_iff]
        split <;> simp [load4] <;> rfl
      | [_,_,_] => rfl
      | [_,_] => rfl
      | [_] => rfl
      | [] => rfl
    · match rest with
      | _ :: _ :: _ :: _ :: _ => rfl
      | [_,_,_] => rfl
      | [_,_] => rfl
      | [_] => rfl
      | [] => rfl

/-- Before reading any padding bit, prove the byte index is in the
requested tape and all page-count and byte-count arithmetic fits. -/
theorem tape_bounds {size : Nat} (large : slots * page < size) (cap : size ≤ maximum) :
    let bits := prefixProgram.tapeBits size slots page
    let bytes := prefixProgram.tapeBytes bits
    let unit := prefixProgram.byteBits
    size + page < 2^32 ∧ 0 < page ∧ slots ≤ pageCount size page ∧
      0 < unit ∧ bits + (unit - 1) < 2^32 ∧
      (bits % unit ≠ 0 → bits / unit < bytes ∧ bits % unit < 32) := by
  simp only [PrefixProgram.tapeBits, if_pos large, PrefixProgram.tapeBytes]
  simp only [prefixProgram, slots, page, pageCount, maximum] at *
  omega

/-- C uses a null tape for resident data. For scheduled data it
tests the high bits of the last schedule byte with a right shift. -/
def finishPrefix (size : Nat) (tail : List Byte) : Option Prefix := do
  guard (size ≠ 0 ∧ size ≤ maximum)
  let bits := prefixProgram.tapeBits size slots page
  let n := prefixProgram.tapeBytes bits
  guard (n ≤ tail.length)
  let tape := tail.take n
  if bits % prefixProgram.byteBits ≠ 0 then
    let last ← tape[bits / prefixProgram.byteBits]?
    guard (last.toNat >>> (bits % prefixProgram.byteBits) = 0)
  let payload := tail.drop n
  guard (payload.length ≠ 0 ∧ (size ≤ slots * page → payload.length ≤ size))
  return ⟨size, tape, payload⟩

def readPrefix (body : List Byte) : Option Prefix := do
  guard (body.length < maximum)
  let (size, tail) ← prefixLength body
  finishPrefix size tail

/-- Enforce the witness requirements at the caller, outside z16_size. -/
def admitted (body : List Byte) (physical : Nat) : Option Prefix := do
  guard (body.length + 1 ≤ physical ∧ physical ≤ maximum)
  let h ← readPrefix body
  guard (h.size ≤ 16 * physical)
  return h

private def fromCompact (body : List Byte) (physical : Nat) : Option Prefix := do
  let (size, tail) ← compact body
  let bits := choiceBits size
  let bytes := (bits + 7) / 8
  let tape := tail.take bytes
  guard (0 < size ∧ size ≤ 4000000 ∧ size ≤ 16 * physical)
  guard (body.length + 1 ≤ physical ∧ physical ≤ 4000000)
  guard (bytes < tail.length ∧ (bytes = 0 → tail.length ≤ size))
  if bits % 8 ≠ 0 then
    let last ← tape.getLast?
    guard (last.toNat < 2 ^ (bits % 8))
  return ⟨size, tape, tail.drop bytes⟩

private theorem fromCompact_eq (body : List Byte) (physical : Nat) :
    fromCompact body physical = admit body physical := by
  simp only [fromCompact, compact, admit, bind, Option.bind_assoc, pure, Option.bind_some]
  rfl

theorem admitted_eq (body : List Byte) (physical : Nat) :
    admitted body physical = admit body physical := by
  rw [← fromCompact_eq]
  unfold admitted readPrefix finishPrefix fromCompact
  rw [length_eq]
  cases l : compact body with
  | none =>
    by_cases h : body.length + 1 ≤ physical ∧ physical ≤ maximum <;>
      simp [guard, h] <;> rfl
  | some data =>
    obtain ⟨size, tail⟩ := data
    have bits : prefixProgram.tapeBits size slots page = choiceBits size := by
      unfold PrefixProgram.tapeBits pageCount prefixProgram
      split <;> simp only [page, slots, choiceBits] at * <;> omega
    apply Option.ext
    intro h
    simp only [bits, bind, Option.bind_some, PrefixProgram.tapeBytes,
      show prefixProgram.byteBits = 8 by rfl, show (8 : Nat) - 1 = 7 by decide]
    by_cases rem : choiceBits size % 8 = 0 <;>
      simp [rem, guard, Option.bind_eq_some_iff, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_zero_iff]
    · simp only [maximum, slots, page, choiceBits]
      grind
    · by_cases enough : (choiceBits size + 7) / 8 ≤ tail.length
      · rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left enough,
            show (choiceBits size + 7) / 8 - 1 = choiceBits size / 8 by omega]
        simp only [maximum, slots, page, choiceBits] at *
        grind
      · simp [enough, show ¬(choiceBits size + 7) / 8 < tail.length by omega]

end RegScript.Zstd.Native
