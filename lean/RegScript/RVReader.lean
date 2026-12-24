import RegScript.RV64
import RegScript.RVLeaves
import RegScript.Wire

/-! The reader points to a consecutive data pointer, length, and
position. The caller supplies the indicated reads from disjoint
backed objects. The unread suffix begins at `pos`. -/
namespace RegScript.RVReader
open RV64

def header (r pos : Nat) (wire : Bytes) : List Event :=
  [.read 8 (r+8) (pos+wire.length), .read 8 (r+16) pos]

def visit (r data pos : Nat) (b : UInt8) : List Event :=
  [.read 8 r data, .write 8 (r+16) (pos+1), .read 1 (data+pos) b.toNat]

def byteEvents (r out data pos : Nat) (wire : Bytes) : List Event :=
  header r pos wire ++ match wire.head? with
    | none => []
    | some b => visit r data pos b ++ [.write 1 out b.toNat]

private def byteEffects (m : Alu) (r out : Nat) : Trace :=
  .read 8 (m.plus r 8) fun len =>
  .read 8 (m.plus r 16) fun pos =>
  let ret := Trace.ret (m.ltU 0 (m.xor pos len))
  if pos = len then ret else
  .read 8 (m.plus r 0) fun data =>
  .write 8 (m.plus r 16) (m.plus pos 1) <|
  .read 1 (m.plus (m.plus data pos) 0) fun b =>
  .write 1 (m.plus out 0) (m.byte b) ret

private theorem execute_byte (m : Alu) (regs : Registers) :
    run m (load rsByteBytes 0) 12 0 regs = byteEffects m (regs 10) (regs 11) := by rfl

private theorem changed {x y : Nat} (ne : x ≠ y) : sltu 0 (x ^^^ y) = 1 := by
  have nz : 0 < x ^^^ y := Nat.pos_of_ne_zero fun eq => ne (by
    have h := congrArg (fun z => x ^^^ z) eq
    simpa [← Nat.xor_assoc] using h.symm)
  exact if_pos nz

/-- EOF leaves both the cursor and the output untouched. -/
theorem call_byte (regs : Registers) (r out data pos : Nat) (wire : Bytes)
    (reader : r + 24 ≤ 2^64) (dst : out < 2^64)
    (length : pos + wire.length < 2^64) (space : data + (pos + wire.length) ≤ 2^64) :
    (call rsByteBytes 12 r out regs).matches (byteEvents r out data pos wire)
      (if wire.head?.isSome then 1 else 0) := by
  rw [call, execute_byte]
  change (byteEffects rv r out).matches _ _
  cases wire with
  | nil =>
    simp [byteEffects, byteEvents, header, Trace.matches, Trace.reaches, rv, sltu, add]
    omega
  | cons b bs =>
    simp only [List.length_cons] at length space
    have ne : pos ≠ pos + (bs.length+1) := by omega
    have b8 := b.toNat_lt
    simp only [byteEffects, byteEvents, header, visit, List.head?_cons, List.length_cons,
      List.cons_append, List.nil_append, Option.isSome_some, Trace.matches, Trace.reaches, rv, ne,
      changed ne, ↓reduceIte]
    simp [add]
    omega

/-- A null output skips the borrow. With a nonnull output the machine
stores the length, reloads pos and stores the borrowed pointer. -/
def takeEvents (r out data pos n : Nat) (wire : Bytes) : List Event :=
  header r pos wire ++ match Wire.span n wire with
    | none => []
    | some (field, _) =>
      (if out = 0 then [] else
        [.read 8 r data, .write 8 (out+8) field.length, .read 8 (r+16) pos,
         .write 8 out (if data = 0 then 0 else data+pos)]) ++
      [.write 8 (r+16) (pos+field.length)]

private def takeEffects (m : Alu) (r n out : Nat) : Trace :=
  .read 8 (m.plus r 8) fun len =>
  .read 8 (m.plus r 16) fun pos =>
  let left := m.minus len pos
  let ret := Trace.ret (m.xor (m.ltU left n) 1)
  let advance := fun p => Trace.write 8 (m.plus r 16) (m.plus p n) ret
  if left < n then ret else
  if out = 0 then advance pos else
  .read 8 (m.plus r 0) fun data =>
  .write 8 (m.plus out 8) n <|
  .read 8 (m.plus r 16) fun pos' =>
  .write 8 (m.plus out 0)
    (m.mask (m.plus (m.ltU data 1) (2^64-1)) (m.plus data pos)) (advance pos')

private theorem execute_take (m : Alu) (regs : Registers) :
    run m (load rsTakeBytes 0) 18 0 regs =
      takeEffects m (regs 10) (regs 11) (regs 12) := by rfl

theorem remaining (pos left : Nat) (fits : pos + left < 2^64) :
    sub (pos+left) pos = left := by
  unfold sub
  rw [show pos+left+2^64-pos = left+2^64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

theorem not_lt (x y : Nat) : (sltu x y ^^^ 1) = if y ≤ x then 1 else 0 := by
  by_cases h : x < y
  · rw [sltu, if_pos h, if_neg (by omega), Nat.xor_self]
  · rw [sltu, if_neg h, if_pos (by omega), Nat.zero_xor]

/-- The machine masks a null input pointer and otherwise returns the
RV64 address. An empty span may begin just past the last address. -/
def borrowed (data pos : Nat) := if data = 0 then 0 else (data+pos) % 2^64

private theorem borrow (data pos : Nat) :
    (add (sltu data 1) (2^64-1) &&& add data pos) = borrowed data pos := by
  unfold borrowed
  by_cases h : data = 0
  · rw [h, show add (sltu 0 1) (2^64-1) = 0 by decide, Nat.zero_and, if_pos rfl]
  rw [if_neg h, sltu, if_neg (by omega), show add 0 (2^64-1) = 2^64-1 by decide,
    Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, add, Nat.mod_mod]

def takeSteps (r out data pos n left : Nat) : List Event :=
  .read 8 (r+8) (pos+left) :: .read 8 (r+16) pos ::
    if n ≤ left then
      (if out = 0 then [] else
        [.read 8 r data, .write 8 (out+8) n, .read 8 (r+16) pos,
         .write 8 out (borrowed data pos)]) ++ [.write 8 (r+16) (pos+n)]
    else []

theorem run_take (regs : Registers) (data pos left : Nat) (pointer : data < 2^64)
    (reader : regs 10 + 24 ≤ 2^64) (dst : regs 12 + 16 ≤ 2^64)
    (length : pos + left < 2^64) :
    (run rv (load rsTakeBytes 0) 18 0 regs).matches
      (takeSteps (regs 10) (regs 12) data pos (regs 11) left)
      (if regs 11 ≤ left then 1 else 0) := by
  rw [execute_take, takeSteps, takeEffects, Trace.matches, Trace.reaches, Trace.reaches]
  simp only [rv, remaining _ _ length, not_lt]
  by_cases h : regs 11 ≤ left
  · by_cases dest : regs 12 = 0 <;>
      simp only [h, dest, Nat.not_lt.mpr h, ↓reduceIte, List.cons_append, List.nil_append,
        Trace.reaches, borrow] <;> simp [add] <;> omega
  simp only [h, Nat.lt_of_not_ge h, ↓reduceIte, Trace.reaches]
  simp [add]
  omega

/-- The cursor advances by the length of the span returned by the
wire parser. The one-past pointer must fit even for an empty span. -/
theorem call_take (regs : Registers) (r out data pos n : Nat) (wire : Bytes)
    (reader : r + 24 ≤ 2^64) (dst : out + 16 ≤ 2^64) (_count : n < 2^64)
    (length : pos + wire.length < 2^64) (ptr : data + pos < 2^64) :
    (call3 rsTakeBytes 18 r n out regs).matches (takeEvents r out data pos n wire)
      (if (Wire.span n wire).isSome then 1 else 0) := by
  have trace : (call3 rsTakeBytes 18 r n out regs).matches
      (takeSteps r out data pos n wire.length) (if n ≤ wire.length then 1 else 0) :=
    run_take (put (put (put regs 10 r) 11 n) 12 out) data pos wire.length (by omega) reader dst length
  have span : (wire.take n).length = n ↔ n ≤ wire.length := by rw [List.length_take]; omega
  simp only [takeEvents, header, Wire.span, span, List.cons_append, List.nil_append]
  by_cases ok : n ≤ wire.length
  · simpa only [takeSteps, ok, ↓reduceIte, List.length_take_of_le ok, borrowed,
      Nat.mod_eq_of_lt ptr, Option.isSome_some] using trace
  simpa only [takeSteps, ok, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] using trace

end RegScript.RVReader
