import RegScript.HeaderTree
import RegScript.ZstdPrimitives

/-! The forward bit buffer in FSE distribution descriptions. A read
leaves exactly the unused high bits of the last byte, so the following
stream begins at the first unread byte even for a short last count. -/
namespace RegScript.Zstd

open RestrictedC

set_option maxRecDepth 4096 in
theorem read_field_source :
    cTree! "../p2mr-program-compression/z16.c" "read_field" ["-D_FORTIFY_SOURCE=0"] =
      readField.tree := rfl

structure Header where
  next : Nat
  bits : Nat
  available : Nat

def buffered (input : ByteArray) (pos next : Nat) : Header :=
  let n := 8 * next - pos
  ⟨next, bitRead input pos n, n⟩

def headerAt (input : ByteArray) (pos : Nat) := buffered input pos ((pos + 7) / 8)

private def refill (input : ByteArray) (width : Nat) (h : Header) : Option Header := do
  let (ptr, next, _) ← runInput readField.take Native.inputOps h.next (input.size - h.next) none
  let shift := readField.appendAt.eval h.available width
  return ⟨next, h.bits ||| (byteAt input ptr <<< shift), h.available + readField.increment⟩

def takeField (input : ByteArray) (width : Nat) (h : Header) :
    Nat → Option (Nat × Header)
  | 0 => none
  | fuel + 1 =>
    if readField.needsByte h.available width then do
      let next ← refill input width h
      takeField input width next fuel
    else
      let value := h.bits &&& readField.mask h.available width
      let bits := h.bits >>> readField.discard.eval h.available width
      let count := h.available - readField.consume.eval h.available width
      some (value, ⟨h.next, bits, count⟩)

/-- The successful take backs the byte actually loaded. A ten-bit
field can require a final refill at nine bits, so every intermediate
fits in a 17-bit buffer and the cursor stays within the allocation. -/
theorem refill_bounds {input : ByteArray} {width ptr next left : Nat} {h : Header}
    (bounded : width ≤ 10) (more : readField.needsByte h.available width)
    (ready : h.bits < 2^h.available)
    (read : runInput readField.take Native.inputOps h.next (input.size - h.next) none =
      some (ptr, next, left)) :
    let shift := readField.appendAt.eval h.available width
    let count := h.available + readField.increment
    ptr < input.size ∧ next = ptr + 1 ∧ next + left = input.size ∧
      shift < 32 ∧ count ≤ 17 ∧ (h.bits ||| (byteAt input ptr <<< shift)) < 2^count := by
  change h.available < width at more
  simp only [readField, Native.input_ops, zstdTake, runInput] at read
  split at read
  · contradiction
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at read
    simp only [readField, FieldCount.eval]
    refine ⟨by omega, by omega, by omega, by omega, by omega, Nat.or_lt_two_pow ?_ ?_⟩
    · exact Nat.lt_of_lt_of_le ready (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [Nat.shiftLeft_eq, Nat.add_comm h.available, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right (show byteAt input ptr < 256 from UInt8.toNat_lt _)
        (Nat.two_pow_pos _)

/-- Both shifts are below the width of unsigned. The mask subtraction
and the debit of available bits cannot underflow, even at width zero. -/
theorem extract_bounds {available width : Nat} (bounded : width ≤ 10)
    (ready : ¬readField.needsByte available width) :
    let shift := readField.maskShift.eval available width
    shift < 32 ∧ readField.discard.eval available width < 32 ∧
      readField.consume.eval available width ≤ available ∧
      readField.subtract ≤ readField.maskBit <<< shift ∧ readField.maskBit <<< shift < 2^32 := by
  change ¬available < width at ready
  simp only [readField, FieldCount.eval, Nat.one_shiftLeft]
  have small := Nat.pow_le_pow_right (by decide : 0 < 2) bounded
  have pos := Nat.two_pow_pos width
  omega

private theorem refill_eq (input : ByteArray) (pos next width : Nat) (loaded : pos ≤ 8 * next)
    (present : next < input.size) :
    refill input width (buffered input pos next) = some (buffered input pos (next + 1)) := by
  have one : bitRead input (8*next) 8 = byteAt input next := by
    simpa [little] using (little_eq input next 1).symm
  simp only [refill, readField, Native.input_ops, zstdTake, runInput, buffered, FieldCount.eval,
    if_neg (show ¬ 1 > input.size - next by omega), Option.map_some, Option.bind,
    bind, pure]
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (bitRead_bound ..),
    Nat.shiftLeft_eq, Nat.mul_comm (byteAt ..), Nat.add_comm (_ * byteAt ..),
    show 8 * (next + 1) - pos = 8 * next - pos + 8 by omega,
    bitRead_add, Nat.add_sub_of_le loaded, one]

theorem takeField_eq (input : ByteArray) (pos next width fuel : Nat)
    (present : next ≤ input.size) (loaded : pos ≤ 8 * next) (small : 8 * next < pos + width + 8)
    (room : pos + width + 8 ≤ 8 * (next + fuel)) :
    takeField input width (buffered input pos next) fuel =
      if pos + width ≤ input.size * 8 then
        some (bitRead input pos width, headerAt input (pos + width))
      else none := by
  induction fuel generalizing next with
  | zero => simp at room; omega
  | succ fuel ih =>
    rw [takeField]
    by_cases more : readField.needsByte (buffered input pos next).available width
    · rw [if_pos more]
      change 8 * next - pos < width at more
      by_cases ok : next < input.size
      · rw [refill_eq _ _ _ _ loaded ok]
        simp only [bind, Option.bind]
        exact ih _ (by omega) (by omega) (by omega) (by omega)
      · rw [if_neg (show ¬ pos + width ≤ input.size * 8 by omega)]
        simp [refill, readField, Native.input_ops, zstdTake, runInput, buffered,
          show 1 > input.size - next by omega]
    · rw [if_neg more]
      change ¬ 8 * next - pos < width at more
      simp only [headerAt, buffered, HeaderProgram.mask, readField, FieldCount.eval, Nat.one_shiftLeft]
      have hi : pos + width ≤ input.size * 8 := by omega
      rw [if_pos hi, show (pos + width + 7) / 8 = next by omega,
        show 8*next - pos = width + (8*next - (pos + width)) by omega, bitRead_add,
        Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (bitRead_bound ..), Nat.shiftRight_eq_div_pow,
        Nat.add_mul_div_left _ _ (by exact Nat.two_pow_pos _),
        Nat.div_eq_of_lt (bitRead_bound ..), Nat.zero_add, Nat.add_sub_cancel_left]

/-- A ten-bit count can refill at most twice. The cursor invariant is
preserved for any sequence of fields and truncation fails at the same
bit as in the wire reader. -/
theorem header_eq (input : ByteArray) (pos width : Nat)
    (valid : pos ≤ input.size * 8) (bounded : width ≤ 10) :
    takeField input width (headerAt input pos) 3 =
      if pos + width ≤ input.size * 8 then
        some (bitRead input pos width, headerAt input (pos + width))
      else none := by
  exact takeField_eq input pos ((pos + 7) / 8) width 3 (by omega) (by omega) (by omega) (by omega)

end RegScript.Zstd
