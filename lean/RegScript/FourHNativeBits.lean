import RegScript.FourHNativeCopy
import RegScript.FourHWire

set_option linter.unusedSimpArgs false

/-! The native decoder uses one 32-bit little-endian word to look ahead,
zero-extending the last three bytes. Integer fields on the wire use a
separate loop which reads each bit from its containing byte. -/
namespace RegScript.FourHNative
open FourHWire (Cursor)

private def octet (bytes : ByteArray) (i : Nat) := (bytes[i]?.getD 0).toNat

private theorem octet_lt (bytes : ByteArray) (i : Nat) : octet bytes i < 256 :=
  UInt8.toNat_lt _

private theorem octet_eq (bytes : ByteArray) {i : Nat} (h : i < bytes.size) :
    octet bytes i = bytes[i]!.toNat := by simp [octet, h]

private theorem octet_zero (bytes : ByteArray) {i : Nat} (h : bytes.size ≤ i) :
    octet bytes i = 0 := by simp [octet, show ¬i < bytes.size by omega]

private def word (bytes : ByteArray) (offset : Nat) :=
  octet bytes offset ||| octet bytes (offset+1) <<< 8 |||
    octet bytes (offset+2) <<< 16 ||| octet bytes (offset+3) <<< 24

/-- Low-order lookahead before the reader attempts to advance. -/
def peek (c : Cursor) (width : Nat) :=
  (word c.bytes (c.bit / 8) >>> (c.bit % 8)) % 2^width

/-- The unclamped fast path and the tail loop of the C++ lookahead share
the same byte lanes. The last partial word may have zero through three
backed bytes. -/
private structure PeekLayout where
  lanes : List (Nat × Nat)
  tailStride : Nat

private def peekLayout : PeekLayout := ⟨[(0,0), (1,8), (2,16), (3,24)], 8⟩

private def laneSpelling (lane : Nat × Nat) :=
  let load := "uint32_t(p[" ++ toString lane.1 ++ "])"
  if lane.2 = 0 then load else load ++ " << " ++ toString lane.2

private def PeekLayout.cpp (layout : PeekLayout) :=
  "unsigned int peek(unsigned int width) const {\n    const size_t offset = this->position / 8;\n    const size_t remaining = this->size - offset;\n    const uint8_t *p = this->bytes + offset;\n    uint32_t word = 0;\n    if (remaining >= " ++ toString layout.lanes.length ++ ") {\n        word = " ++ String.intercalate " | " (layout.lanes.map laneSpelling) ++ ";\n    } else {\n        for (size_t i = 0; i < remaining; ++i)\n            word |= uint32_t(p[i]) << (" ++ toString layout.tailStride ++ " * i);\n    }\n    return (word >> (this->position % 8)) & ((uint32_t{1} << width) - 1);\n}"

private def PeekLayout.load (layout : PeekLayout) (bs : ByteArray) (off : Nat) :=
  let remaining := bs.size-off
  if remaining ≥ layout.lanes.length then
    layout.lanes.foldl (fun acc p => acc ||| octet bs (off+p.1) <<< p.2) 0
  else
    (List.range remaining).foldl (fun acc i => acc ||| octet bs (off+i) <<< (layout.tailStride*i)) 0

set_option maxRecDepth 32768 in
theorem peek_source : fourHCpp! "Bits::peek" = peekLayout.cpp := by decide +kernel

private theorem load_eq (bs : ByteArray) (off : Nat) :
    peekLayout.load bs off = word bs off := by
  unfold PeekLayout.load
  by_cases wide : 4 ≤ bs.size-off
  · rw [if_pos (show bs.size-off ≥ peekLayout.lanes.length from wide)]
    simp [peekLayout, word]
  · rw [if_neg (show ¬bs.size-off ≥ peekLayout.lanes.length from wide)]
    have h : bs.size-off = 0 ∨ bs.size-off = 1 ∨ bs.size-off = 2 ∨ bs.size-off = 3 := by omega
    rcases h with h|h|h|h
    all_goals
      simp [h, peekLayout, List.range_succ, word, octet_zero _ (show bs.size ≤ off+3 by omega)]
    all_goals
      first
      | rw [octet_zero _ (show bs.size ≤ off+2 by omega)]
      | skip
      first
      | rw [octet_zero _ (show bs.size ≤ off+1 by omega)]
      | skip
      first
      | rw [octet_zero _ (show bs.size ≤ off by omega)]
      | skip
      simp

/-- Evaluating the two actual load paths and the unsigned mask gives the
single zero-extended window used by the subsequent wire proofs. -/
theorem native_peek_eq (c : Cursor) (width : Nat) :
    (peekLayout.load c.bytes (c.bit/8) >>> (c.bit%8)) &&& (2^width-1) = peek c width := by
  rw [load_eq, Nat.and_two_pow_sub_one_eq_mod]
  rfl

private theorem byte_high (bs : ByteArray) (idx : Nat) {bit : Nat} (h : 8 ≤ bit) :
    (octet bs idx).testBit bit = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (octet_lt _ _) (Nat.pow_le_pow_right (by decide : 0 < 2) h)

private theorem word_bit (bs : ByteArray) (off j : Nat) (h : j < 32) :
    (word bs off).testBit j = (octet bs (off+j/8)).testBit (j%8) := by
  simp only [word, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases a : j < 8
  · simp [show ¬j ≥ 8 by omega, show ¬j ≥ 16 by omega, show ¬j ≥ 24 by omega,
      Nat.div_eq_of_lt a, Nat.mod_eq_of_lt a]
  · rw [byte_high _ off (by omega)]
    by_cases b : j < 16
    · simp [show j ≥ 8 by omega, show ¬j ≥ 16 by omega, show ¬j ≥ 24 by omega,
        show j/8=1 by omega, show j%8=j-8 by omega]
    · rw [byte_high _ (off+1) (by omega)]
      by_cases d : j < 24
      · simp [show j ≥ 16 by omega, show ¬j ≥ 24 by omega,
          show j/8=2 by omega, show j%8=j-16 by omega]
      · simp [show j ≥ 24 by omega, byte_high _ (off+2) (show 8 ≤ j-16 by omega),
          show j/8=3 by omega, show j%8=j-24 by omega]

theorem peek_bit (c : Cursor) {w i : Nat} (width : w ≤ 25) (within : i < w) :
    (peek c w).testBit i =
      ((c.bytes[(c.bit+i)/8]?.getD 0).toNat).testBit ((c.bit+i)%8) := by
  simp only [peek, Nat.testBit_mod_two_pow, decide_eq_true within, Bool.true_and,
    Nat.testBit_shiftRight, word_bit _ _ _ (by omega : c.bit%8+i < 32)]
  rw [show c.bit / 8 + (c.bit % 8+i)/8 = (c.bit+i)/8 by omega,
      show (c.bit%8+i)%8 = (c.bit+i)%8 by omega]
  rfl

private theorem fields (c : Cursor) (w i n : Nat) (width : w ≤ 25)
    (fits : c.bit+w ≤ c.bytes.size*8) (endAt : i+n = w) :
    forIn (List.range' i n) (peek c w % 2^i)
      (fun j acc => some (ForInStep.yield (acc +
        ((c.bytes[(c.bit+j)/8]!.toNat >>> ((c.bit+j)%8)) % 2) <<< j))) =
      some (peek c w % 2^w) := by
  induction n generalizing i with
  | zero => simp_all
  | succ n ih =>
    have idx : i < w := by omega
    have live : (c.bit+i)/8 < c.bytes.size := by omega
    have b := congrArg Bool.toNat (peek_bit c width idx)
    simp only [Nat.toNat_testBit] at b
    have sample : (c.bytes[(c.bit+i)/8]!.toNat >>> ((c.bit+i)%8)) % 2 =
        peek c w / 2^i % 2 := by
      rw [Nat.shiftRight_eq_div_pow, ←octet_eq _ live]
      exact b.symm
    rw [List.range'_succ, List.forIn_cons]
    simp only [Option.bind_eq_bind, Option.bind_some, sample, Nat.shiftLeft_eq,
      Nat.mul_comm (peek c w / 2^i % 2), ←Nat.mod_pow_succ]
    simpa only [Nat.shiftLeft_eq] using ih (i+1) (by omega)

theorem bits_eq_peek (c : Cursor) {w : Nat} (width : w ≤ 25) :
    FourHWire.bits w c = if c.bit+w ≤ c.bytes.size*8 then
      some (peek c w, {c with bit := c.bit+w}) else none := by
  by_cases fits : c.bit+w ≤ c.bytes.size*8
  · have steps := fields c w 0 w width fits (by omega)
    have small : peek c w < 2^w := Nat.mod_lt _ (Nat.two_pow_pos _)
    simp [Nat.mod_one, Nat.mod_eq_of_lt small] at steps
    simp [FourHWire.bits, guard, fits, steps]
  · simp [FourHWire.bits, guard, fits]

private theorem peek_tail (c : Cursor) (live : c.bit ≤ c.bytes.size*8)
    (last : c.bytes.size*8-c.bit < 8) :
    peek c 8 = peek c (c.bytes.size*8-c.bit) := by
  let left := c.bytes.size*8-c.bit
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases short : i < left
  · rw [peek_bit _ (by decide) (show i < 8 by omega),
      peek_bit _ (show left ≤ 25 by omega) short]
  · have small : peek c left < 2^left := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : left ≤ i)))]
    by_cases eight : i < 8
    · rw [peek_bit _ (by decide) eight]
      have past : c.bytes.size ≤ (c.bit+i)/8 := by dsimp [left] at short; omega
      change (octet c.bytes _).testBit _ = false
      simp [octet_zero _ past]
    · apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 8))
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i))

/-- With a live cursor, the native final-byte check has exactly the wire
padding acceptance criterion. Both reject every trailing whole byte. -/
theorem finished_eq (c : Cursor) (live : c.bit ≤ c.bytes.size*8) :
    (FourHWire.padding.run' c).isSome =
      decide ((c.bit+7)/8 = c.bytes.size ∧ peek c 8 = 0) := by
  let left := c.bytes.size*8-c.bit
  by_cases last : left < 8
  · have fits : c.bit+left ≤ c.bytes.size*8 := by dsimp [left]; omega
    have ceil : (c.bit+7)/8 = c.bytes.size := by dsimp [left] at last; omega
    simp [StateT.run', FourHWire.padding, guard, bind, pure, failure, Alternative.failure, StateT.failure, StateT.bind, StateT.pure, get, getThe,
      MonadStateOf.get, StateT.get, left, last, bits_eq_peek c (show left ≤ 25 by omega),
      fits, ceil, peek_tail c live last]
    split <;> simp_all [StateT.pure, StateT.failure] <;> rfl
  · have ceil : (c.bit+7)/8 ≠ c.bytes.size := by dsimp [left] at last; omega
    simp [StateT.run', FourHWire.padding, guard, bind, pure, failure, Alternative.failure, StateT.failure, StateT.bind, StateT.pure, get, getThe,
      MonadStateOf.get, StateT.get, left, last, ceil]

def field (n : Nat) : FourHWire.Read Nat := fun c =>
  if c.bit+n ≤ c.bytes.size*8 then some (peek c n, {c with bit := c.bit+n}) else none

theorem field_eq {n : Nat} (small : n ≤ 25) : field n = FourHWire.bits n := by
  funext c
  exact (bits_eq_peek c small).symm

end RegScript.FourHNative
