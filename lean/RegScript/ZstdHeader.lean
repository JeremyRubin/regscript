import RegScript.CSourceFrontend
import RegScript.ZstdWord

/-! The forward bit buffer in FSE distribution descriptions. A read
leaves exactly the unused high bits of the last byte, so the following
stream begins at the first unread byte even for a short last count. -/
namespace RegScript.Zstd

local elab "headerC!" name:str : term => do
  let body ← CSource.clangDefinition name.getString (← Lean.getFileName)
    "../p2mr-program-compression/z16.c" #[]
  return Lean.mkStrLit body

theorem read_field_source : headerC! "read_field" =
"static _Bool read_field(Header *h, unsigned int width, unsigned int *value) {
    while (h->available < width)
        {
            const uint8_t *next = take(&h->in, 1);
            if (!next)
                return 0;
            h->bits |= (unsigned int)*next << h->available;
            h->available += 8;
        }
    *value = h->bits & ((1U << width) - 1);
    h->bits >>= width;
    h->available -= width;
    return 1;
}" := rfl

structure Header where
  next : Nat
  bits : Nat
  available : Nat

private def buffered (input : ByteArray) (pos next : Nat) : Header :=
  let n := 8 * next - pos
  ⟨next, bitRead input pos n, n⟩

def headerAt (input : ByteArray) (pos : Nat) := buffered input pos ((pos + 7) / 8)

private def refill (input : ByteArray) (h : Header) : Header :=
  ⟨h.next + 1, h.bits ||| (byteAt input h.next <<< h.available), h.available + 8⟩

private def takeField (input : ByteArray) (width : Nat) (h : Header) :
    Nat → Option (Nat × Header)
  | 0 => none
  | fuel + 1 =>
    if h.available < width then do
      guard (h.next < input.size)
      takeField input width (refill input h) fuel
    else
      some (h.bits &&& (2^width - 1), ⟨h.next, h.bits >>> width, h.available - width⟩)

private theorem refill_eq (input : ByteArray) (pos next : Nat) (loaded : pos ≤ 8 * next) :
    refill input (buffered input pos next) = buffered input pos (next + 1) := by
  have one : bitRead input (8*next) 8 = byteAt input next := by
    simpa [little] using (little_eq input next 1).symm
  unfold refill buffered
  dsimp only
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (bitRead_bound ..),
    Nat.shiftLeft_eq, Nat.mul_comm (byteAt ..), Nat.add_comm (_ * byteAt ..),
    show 8 * (next + 1) - pos = 8 * next - pos + 8 by omega,
    bitRead_add, Nat.add_sub_of_le loaded, one]

private theorem takeField_eq (input : ByteArray) (pos next width fuel : Nat)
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
    by_cases more : 8 * next - pos < width
    · rw [if_pos (show (buffered input pos next).available < width from more)]
      have atNext : (buffered input pos next).next = next := rfl
      by_cases ok : next < input.size
      · simp only [guard, atNext, if_pos ok, pure, bind]
        rw [refill_eq _ _ _ loaded, ih _ (by omega) (by omega) (by omega) (by omega)]
        rfl
      · rw [if_neg (show ¬ pos + width ≤ input.size * 8 by omega)]
        simp [guard, atNext, ok]
    · rw [if_neg (show ¬(buffered input pos next).available < width from more)]
      unfold headerAt buffered
      dsimp only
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
