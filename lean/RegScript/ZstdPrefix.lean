import RegScript.ZstdPrimitives
import RegScript.Zstd

/-! C checks the decoded size and tape before receiving storage. The
witness-size checks belong to the caller. Keep them separate here. -/
namespace RegScript.Zstd.Native

open WordEncoding (Byte unpackCompact readLE)

theorem read_prefix_source : z16Function! "read_prefix" =
"static unsigned int read_prefix(Input *in, const uint8_t **tape) {
    if (!in->p || in->n >= MAX_BYTES)
        return 0;
    const uint8_t *tag = take(in, 1);
    if (!tag || !*tag || *tag == 255)
        return 0;
    unsigned int size = *tag;
    if (*tag >= 253) {
        const uint8_t *p = take(in, *tag == 253 ? 2 : 4);
        if (!p)
            return 0;
        size = *tag == 253 ? le16(p) : le32(p);
        if (size < (*tag == 253 ? 253U : 65536U) || size > MAX_BYTES)
            return 0;
    }
    *tape = ((void *)0);
    if (size > SLOTS * PAGE) {
        unsigned int bits = 6 * ((size + PAGE - 1) / PAGE - SLOTS);
        *tape = take(in, (bits + 7) / 8);
        if (!*tape || (bits % 8 && ((*tape)[bits / 8] >> (bits % 8))))
            return 0;
    }
    if (!in->n || (!*tape && in->n > size))
        return 0;
    return size;
}" := rfl

theorem z16_size_source : z16Function! "z16_size" =
"_Bool z16_size(const uint8_t *body, size_t body_size, size_t *decoded_size) {
    Input in = {body, body_size};
    const uint8_t *tape;
    unsigned int size = read_prefix(&in, &tape);
    if (!size || !decoded_size)
        return 0;
    *decoded_size = size;
    return 1;
}" := rfl

private def length (body : List Byte) : Option (Nat × List Byte) := do
  let tag :: rest := body | none
  if tag.toNat < 253 then return (tag.toNat, rest)
  if tag.toNat = 253 then
    let a :: b :: rest := rest | none
    let size := le16 a.toNat b.toNat
    guard (253 ≤ size)
    return (size, rest)
  guard (tag.toNat ≠ 255)
  let a :: b :: c :: d :: rest := rest | none
  let size := le32 a.toNat b.toNat c.toNat d.toNat
  guard (65536 ≤ size)
  return (size, rest)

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

private theorem length_eq : length = compact := by
  funext body
  cases body with
  | nil => rfl
  | cons tag rest =>
    have bound := tag.isLt
    by_cases short : tag.toNat < 253
    · simp [length, compact, short, unpackCompact, BitVec.lt_def]
      omega
    have eq : tag = 253 ∨ tag = 254 ∨ tag = 255 := by
      simp only [← BitVec.toNat_inj]
      change tag.toNat = 253 ∨ tag.toNat = 254 ∨ tag.toNat = 255
      omega
    rcases eq with rfl | rfl | rfl
    · match rest with
      | a :: b :: bs =>
        simp [length, compact, unpackCompact, guard, BitVec.le_def, load2]
        split <;> simp [load2] <;> rfl
      | [_] => rfl
      | [] => rfl
    · match rest with
      | a :: b :: c :: d :: bs =>
        simp [length, compact, unpackCompact, guard, BitVec.lt_def, load4, ← Nat.succ_le_iff]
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

/-- C uses a null tape for resident data. For scheduled data it
tests the high bits of the last schedule byte with a right shift. -/
def readPrefix (body : List Byte) : Option Prefix := do
  guard (body.length < maximum)
  let (size, tail) ← length body
  guard (size ≠ 0 ∧ size ≤ maximum)
  let bits := if slots * page < size then 6 * ((size + page - 1) / page - slots) else 0
  let n := (bits + 7) / 8
  guard (n ≤ tail.length)
  let tape := tail.take n
  if bits % 8 ≠ 0 then
    let last ← tape[bits / 8]?
    guard (last.toNat >>> (bits % 8) = 0)
  let payload := tail.drop n
  guard (payload.length ≠ 0 ∧ (size ≤ slots * page → payload.length ≤ size))
  return ⟨size, tape, payload⟩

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
  unfold admitted readPrefix fromCompact
  rw [length_eq]
  cases l : compact body with
  | none =>
    by_cases h : body.length + 1 ≤ physical ∧ physical ≤ maximum <;>
      simp [guard, h] <;> rfl
  | some data =>
    obtain ⟨size, tail⟩ := data
    have bits : (if slots * page < size then 6 * ((size + page - 1) / page - slots) else 0)
        = choiceBits size := by
      split <;> simp only [page, slots, choiceBits] at * <;> omega
    apply Option.ext
    intro h
    simp only [bits, bind, Option.bind_some]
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
