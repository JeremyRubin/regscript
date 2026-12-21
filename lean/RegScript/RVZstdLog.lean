import RegScript.RV64
import RegScript.RVLeaves
import RegScript.ZstdPrimitives

/-! Clang folds the portable shift loop into a sequence of shifts and
ORs, followed by a parallel bit count. The first part leaves only 32
possible inputs to the second part. The inlined version in start_bits
has a byte input, so three shifts suffice there. -/
namespace RegScript.RVZstd
open RV64 Zstd

private def spread (m : Alu) (x width : Nat) := m.join x (m.shift x width)

private def count (m : Alu) (bits : Nat) :=
  let inv := m.xor bits (2^64 - 1)
  let pairs := m.minus inv (m.mask (m.right inv 1) (m.plus 0x55555000 0x555))
  let mask := m.plus 0x33333000 0x333
  let quads := m.plus (m.mask pairs mask) (m.mask (m.right pairs 2) mask)
  let bytes := m.mask (m.plus quads (m.right quads 4)) (m.plus 0x0f0f1000 (2^64 - 0xf1))
  let total := m.mul bytes (m.plus 0x01010000 0x101)
  m.xor (m.shift total 24) 31

/-- `k` is the highest set bit of the unsigned input. Each shift
doubles the width of the contiguous run of ones ending at k. Bits
above k preserve exactly the RV64 sign extension of the input. -/
private structure Filled (k width x : Nat) : Prop where
  bound : k < 32
  below : ∀ i, i ≤ k → k < i + width → x.testBit i = true
  above : ∀ i, k < i → x.testBit i = decide (k = 31 ∧ i < 64)

private theorem initial {x : Nat} (pos : 0 < x) (fits : x < 2^32) :
    Filled x.log2 1 (sx 32 x) := by
  have ne : x ≠ 0 := by omega
  have bound : x.log2 < 32 := (Nat.log2_lt ne).mpr fits
  have top : x.testBit x.log2 = true := Nat.testBit_log2 ne
  have over : ∀ i, x.log2 < i → x.testBit i = false :=
    fun _ h => Nat.testBit_lt_two_pow ((Nat.log2_lt ne).mp h)
  by_cases small : x < 2^31
  · rw [sx, if_pos small]
    have low : x.log2 < 31 := (Nat.log2_lt ne).mpr small
    refine ⟨bound, fun i hi hw => ?_, fun i hi => ?_⟩
    · rwa [show i = x.log2 by omega]
    · simp [over i hi, show x.log2 ≠ 31 by omega]
  · have sign : x.log2 = 31 := (Nat.log2_eq_iff ne).mpr ⟨by omega, fits⟩
    have repr : sx 32 x = (2^32 - 1) <<< 32 ||| x := by
      rw [sx, if_neg small, ← Nat.shiftLeft_add_eq_or_of_lt fits, Nat.shiftLeft_eq]
    rw [repr]
    refine ⟨bound, fun i hi hw => ?_, fun i hi => ?_⟩
    · simp [Nat.testBit_or, show i = x.log2 by omega, top]
    · rw [Nat.testBit_or, over i hi, Bool.or_false, Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one]
      simp [show i ≥ 32 by omega, sign, show (i - 32 < 32) ↔ (i < 64) by omega]

private theorem shift_eq (x : Nat) {w : Nat} (pos : 0 < w) (small : w < 32) :
    srlw x w = (x % 2^32) >>> w := by
  have fits : x % 2^32 < 2^32 := Nat.mod_lt _ (by decide)
  rw [srlw, Nat.mod_eq_of_lt small, sx, if_pos]
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
  exact Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) (by omega))

private theorem Filled.step {k w x : Nat} (h : Filled k w x) (pos : 0 < w) (small : w < 32) :
    Filled k (w+w) (spread rv x w) := by
  change Filled k _ (x ||| srlw x w)
  rw [shift_eq x pos small]
  have bound := h.bound
  refine ⟨bound, fun i hi hw => ?_, fun i hi => ?_⟩
  · rw [Nat.testBit_or]
    by_cases near : k < i + w
    · simp [h.below i hi near]
    · rw [Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, h.below (w+i) (by omega) (by omega)]
      simp [show w + i < 32 by omega]
  · rw [Nat.testBit_or, h.above i hi, Nat.testBit_shiftRight,
      Nat.testBit_mod_two_pow, h.above (w+i) (by omega)]
    by_cases sign : k = 31
    · simp [show ¬w + i < 32 by omega]
    · simp [sign]

private def filledMask (k : Nat) := if k = 31 then 2^64 - 1 else 2^(k+1) - 1

private theorem Filled.done {k w x : Nat} (h : Filled k w x) (wide : k < w) :
    x = filledMask k := by
  apply Nat.eq_of_testBit_eq
  intro i
  have bound := h.bound
  by_cases lo : i ≤ k
  · rw [h.below i lo (by omega)]
    unfold filledMask
    split <;> rw [Nat.testBit_two_pow_sub_one] <;> simp [show i < 64 by omega, show i < k+1 by omega]
  · rw [h.above i (by omega)]
    unfold filledMask
    split <;> rw [Nat.testBit_two_pow_sub_one] <;> simp_all <;> omega

/- Exhaust the possible inputs of the parallel count in the kernel. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem count_eq (k : Nat) (bound : k < 32) : count rv (filledMask k) = k := by
  have check : ∀ i : Fin 32, count rv (filledMask i.val) = i.val := by decide +kernel
  exact check ⟨k, bound⟩

private def log32 (m : Alu) (x : Nat) : Trace :=
  if x ≥ m.plus 0 2 then
    let v := spread m (spread m x 1) 2
    let u := spread m (spread m v 4) 8
    .ret (count m (spread m u 16))
  else .ret (m.plus 0 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem execLog (m : Alu) (r : Registers) :
    run m (load floorLog2Bytes 0) 35 0 r = log32 m (r 10) := by rfl

theorem call_floor_log2 (r : Registers) {x : Nat} (pos : 0 < x) (fits : x < 2^32) :
    (call floorLog2Bytes 35 (sx 32 x) (r 11) r).matches [] (Native.floorLog2 x) := by
  rw [call, execLog, Native.floorLog2_eq pos fits]
  change (log32 rv (sx 32 x)).matches [] x.log2
  unfold log32
  split
  · have a := (initial pos fits).step (by decide) (by decide)
    have b := a.step (by decide) (by decide)
    have c := b.step (by decide) (by decide)
    have d := c.step (by decide) (by decide)
    have e := d.step (by decide) (by decide)
    rw [Trace.matches, Trace.reaches, e.done e.bound]
    exact count_eq _ e.bound
  · next tiny =>
      change ¬sx 32 x ≥ 2 at tiny
      unfold sx at tiny
      have one : x = 1 := by split at tiny <;> omega
      rw [one]
      rfl

def log8 (m : Alu) (x : Nat) :=
  let a := m.join x (m.right x 1)
  let b := m.join a (m.right a 2)
  count m (m.join b (m.right b 4))

private theorem narrow {x w : Nat} (byte : x < 256) (pos : 0 < w) (small : w < 32) :
    spread rv x w = x ||| x >>> w ∧ x ||| x >>> w < 256 := by
  change x ||| srlw x w = _ ∧ _
  rw [shift_eq _ pos small, Nat.mod_eq_of_lt (by omega : x < 2^32)]
  exact ⟨rfl, Nat.or_lt_two_pow (n := 8) byte (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) byte)⟩

theorem log8_eq {x : Nat} (pos : 0 < x) (byte : x < 256) :
    log8 rv x = x.log2 := by
  have first := initial pos (by omega : x < 2^32)
  rw [sx, if_pos (by omega)] at first
  have a := first.step (by decide) (by decide)
  obtain ⟨ea, ha⟩ := narrow byte (by decide : 0 < 1) (by decide)
  rw [ea] at a
  have b := a.step (by decide) (by decide)
  obtain ⟨eb, hb⟩ := narrow ha (by decide : 0 < 2) (by decide)
  rw [eb] at b
  have c := b.step (by decide) (by decide)
  rw [(narrow hb (by decide : 0 < 4) (by decide)).1] at c
  have bound : x.log2 < 8 := (Nat.log2_lt (by omega : x ≠ 0)).mpr byte
  change count rv _ = _
  exact (congrArg (count rv) (c.done bound)).trans (count_eq _ c.bound)

private def finish (m : Alu) (ptr offset top : Nat) :=
  Trace.write 4 (m.plus ptr 8) (m.low (m.plus top (m.left offset 3))) (.ret (m.plus 0 1))

private def startEffects (m : Alu) (ptr base n : Nat) : Trace :=
  if n = 0 then .ret (m.plus 0 0) else
  let offset := m.plus n (2^64 - 1)
  let last := m.plus (m.plus base offset) 0
  .read 1 last fun byte =>
    if byte = 0 then .ret (m.plus 0 0) else
    .write 8 (m.plus ptr 0) base <|
    .read 1 last fun x =>
      if x ≥ m.plus 0 2 then finish m ptr offset (log8 m x)
      else finish m ptr offset (m.plus 0 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem execStart (m : Alu) (r : Registers) :
    run m (load startBitsBytes 0) 42 0 r = startEffects m (r 10) (r 11) (r 12) := by rfl

private theorem finish_eq {ptr off x : Nat} (record : ptr + 16 ≤ 2^64)
    (limit : off < 4000000) (pos : 0 < x) (byte : x < 256) :
    (if x ≥ rv.plus 0 2 then finish rv ptr off (log8 rv x)
      else finish rv ptr off (rv.plus 0 0)) =
      .write 4 (ptr + 8) (8 * off + x.log2) (.ret 1) := by
  have write : finish rv ptr off x.log2 = .write 4 (ptr + 8) (8 * off + x.log2) (.ret 1) := by
    have h : x.log2 < 8 := (Nat.log2_lt (by omega : x ≠ 0)).mpr byte
    change Trace.write 4 (add ptr 8) (add x.log2 (slli off 3) % 2^32) (.ret 1) = _
    rw [show add ptr 8 = ptr + 8 from Nat.mod_eq_of_lt (by omega),
      slli, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : off * 2^3 < 2^64),
      add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      show x.log2 + off * 2^3 = 8 * off + x.log2 by omega]
  rw [log8_eq pos byte]
  split
  · exact write
  · next small =>
      change ¬x ≥ 2 at small
      rw [show x = 1 by omega] at write ⊢
      exact write

/-- On success the compiler reloads the final byte after writing the
base pointer. This event list requires the same value on both loads. -/
def startEvents (ptr base : Nat) (input : ByteArray) (result : Option Nat) : List Event :=
  let i := input.size - 1
  match input[i]? with
  | none => []
  | some byte =>
    let read := Event.read 1 (base + i) byte.toNat
    read :: match result with
    | none => []
    | some left => [.write 8 ptr base, read, .write 4 (ptr+8) left]

/-- The caller supplies separate storage for the Bits record and input.
For every admitted buffer the trace matches the generated cursor,
including both failure paths and the complete bit count on success. -/
theorem call_start_bits (r : Registers) (input : ByteArray) {ptr base : Nat}
    (record : ptr + 16 ≤ 2^64) (buffer : base + input.size ≤ 2^64)
    (limit : input.size ≤ 4000000) :
    let result := Native.start input
    (call3 startBitsBytes 42 ptr base input.size r).matches
      (startEvents ptr base input result) (if result.isSome then 1 else 0) := by
  rw [Native.start_eq, call3, execStart]
  change (startEffects rv ptr base input.size).matches _ _
  by_cases empty : input.size = 0
  · have absent : input[input.size - 1]? = none := getElem?_neg _ _ (by omega)
    simp only [startBits, startEvents, absent]
    rw [startEffects, if_pos empty]
    rfl
  have last : input.size - 1 < input.size := by omega
  have offset : rv.plus input.size (2^64 - 1) = input.size - 1 := by
    change add _ _ = _
    rw [add, show input.size + (2^64 - 1) = input.size - 1 + 2^64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have addr : rv.plus (rv.plus base (input.size - 1)) 0 = base + (input.size - 1) := by
    change add (add _ _) _ = _
    rw [add, add, Nat.mod_eq_of_lt (by omega), Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  have ptrEq : rv.plus ptr 0 = ptr := Nat.mod_eq_of_lt (by omega : ptr + 0 < 2^64)
  let byte := input[input.size - 1]
  have present : input[input.size - 1]? = some byte := getElem?_pos input _ last
  simp only [startEffects, empty, if_false, offset, addr, ptrEq, startBits, startEvents, present]
  have bound := byte.toNat_lt
  by_cases zero : byte = 0
  · simp [zero, guard, Trace.matches, Trace.reaches]
    rfl
  · have nz : byte.toNat ≠ 0 := fun eq => zero (UInt8.toNat_inj.mp eq)
    have ok := finish_eq record (by omega : input.size - 1 < 4000000) (Nat.pos_of_ne_zero nz) bound
    simp [guard, zero, nz, Trace.matches, Trace.reaches, ok]
    exact bound

end RegScript.RVZstd
