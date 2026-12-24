import RegScript.Compute
import RegScript.CSourceFrontend
import RegScript.CSource.Memory.Uleb
import RegScript.Verifier.Programs.Walk

namespace RegScript.Header
open RegScript.Compute

/-- LEB128 accumulates disjoint 7-bit fields into the uint32 result. -/
theorem insert_digit {acc shift : Nat} (d : Nat) (clear : acc < 2^shift) :
    acc ||| (d <<< shift) = acc + 2^shift*d := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt clear, Nat.shiftLeft_eq, Nat.mul_comm]
  omega

/-- Cursor loop after enforcing the uint32 width check. The decoded mathematical
value can equivalently be checked at the endpoint, since the limbs are disjoint. -/
def accumulate : Nat → Nat → Nat → List Byte → Option (Nat × List Byte)
  | 0, _, _, _ | _, _, _, [] => none
  | fuel+1, shift, acc, b::rest =>
    let updated := acc ||| ((b.val % 128) <<< shift)
    if b.val < 128 then if shift ≠ 0 ∧ b.val = 0 then none else some (updated, rest)
    else accumulate fuel (shift+7) updated rest

private theorem digit_fits {acc shift : Nat} (b : Byte) (clear : acc < 2^shift) :
    acc + 2^shift * (b.val%128) < 2^(shift+7) := by
  rw [Nat.pow_add]
  have hd : b.val%128 + 1 ≤ 128 := by omega
  have := Nat.mul_le_mul_left (2^shift) hd
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

theorem accumulate_eq (fuel shift acc : Nat) (wire : List Byte) (clear : acc < 2^shift) :
    accumulate fuel shift acc wire = (do
      let (n, rest) ← readUleb fuel wire
      if shift ≠ 0 ∧ n = 0 then none else some (acc+2^shift*n, rest)) := by
  induction fuel generalizing shift acc wire with
  | zero => simp [accumulate, readUleb]
  | succ fuel ih =>
    cases wire with
    | nil => simp [accumulate, readUleb]
    | cons b tail =>
      have room := digit_fits b clear
      simp only [accumulate, readUleb, insert_digit _ clear]
      split <;> rename_i cond
      · simp [Nat.mod_eq_of_lt cond]
      · rw [ih _ _ _ room]
        cases u : readUleb fuel tail with
        | none => simp
        | some pair =>
          obtain ⟨n, rest⟩ := pair
          by_cases zero : n = 0
          · simp [zero]
          · have part : b.val % 128 = b.val - 128 := by have := b.isLt; omega
            simp [zero, Nat.pow_add, part, Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
            omega

/-- At the fifth byte either the byte terminates and fits the top four bits,
or the C reader rejects. Continuing here would exceed the five-byte limit. -/
theorem fifth_byte {acc b : Nat} (clear : acc < 2^28) :
    acc ||| (b <<< 28) < 2^32 ↔ b ≤ 15 := by
  rw [insert_digit b clear]; omega

open RestrictedC

def importedUleb := cTree! "memory.c" "rs_uleb32" []

theorem uleb_source : CSource.UlebRead.read importedUleb = some uleb32 := by
  rw [show importedUleb = uleb32.tree by rfl,CSource.UlebRead.round_trip]

def ulebCode := (CSource.UlebRead.read importedUleb).get (by rw [uleb_source]; rfl)

theorem uleb_code : ulebCode = uleb32 :=
  Option.some.inj ((Option.some_get _).trans uleb_source)

/-- The counted loop ends at the first shift over the limit. Its last
increment cannot wrap and every shift is valid for uint32_t. -/
private theorem shift_bounds :
    uleb32.first ≤ uleb32.last ∧ 0 < uleb32.step ∧ uleb32.last < 32 ∧
    uleb32.last + uleb32.step < 2^32 := by decide +kernel

def nativeU32 := ulebCode.run

/-- Moving the fifth-byte width check to the end of the loop preserves
the result for every wire string, including unterminated and overflowing integers. -/
private theorem early_width (fuel shift acc : Nat) (wire : List Byte)
    (schedule : shift+7*fuel = 35) (clear : acc < 2^shift) :
    uleb32.loop fuel shift acc wire =
      (accumulate fuel shift acc wire).filter (fun p => p.1 < 2^32) := by
  induction fuel generalizing shift acc wire with
  | zero => rfl
  | succ fuel ih =>
    cases wire with
    | nil => rfl
    | cons b tail =>
      have mask : b.val &&& 127 = b.val % 128 := Nat.and_two_pow_sub_one_eq_mod b.val 7
      rw [ReaderProgram.loop]
      simp only [uleb32, Body.eval, Test.eval, Scalar.eval, Bool.and_eq_true, mask]
      simp only [RestrictedC.Comparison.test, decide_eq_true_eq]
      let next := acc ||| ((b.val % 128) <<< shift)
      have room : next < 2^(shift+7) := by rw [show next = _ from insert_digit _ clear]; exact digit_fits b clear
      by_cases fifth : shift = 28
      · subst shift
        have last : fuel = 0 := by omega
        subst fuel
        by_cases terminates : b.val < 128
        · have fits := fifth_byte (b := b.val) clear
          by_cases high : b.val > 15 <;> by_cases zero : b.val = 0 <;>
            simp [accumulate, terminates, Nat.mod_eq_of_lt terminates, zero, high,
              Option.filter_some, fits] <;> omega
        · have high : b.val > 15 := by omega
          simp [accumulate, high, terminates]
      · have h : shift+7 ≤ 28 := by omega
        have fits : next < 2^32 := Nat.lt_of_lt_of_le room
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
        by_cases term : b.val < 128
        · simp only [accumulate, fifth, false_and, if_false, term, if_true]
          by_cases zero : shift ≠ 0 ∧ b.val = 0
          · rw [if_pos zero]; rfl
          · rw [if_neg zero]
            exact (Option.filter_some_pos (p := fun (p : Nat × List Byte) => decide (p.1 < 2^32))
              (a := (next, tail)) (decide_eq_true fits)).symm
        · simpa [accumulate, fifth, term, uleb32] using
            ih (shift+7) next tail (by omega) room

private def read32 (data : List Byte) := do
  let (amount, rest) ← accumulate 5 0 0 data
  if amount < 2^32 then some (amount, rest) else none

/-- Reading a 32-bit declaration and applying the protocol cap is equivalent to
using the four-byte canonical parser directly. This includes invalid encodings. -/
theorem capped_word_eq (wire : List Byte) :
    (read32 wire).filter (fun pair => pair.1 ≤ blockLimit) =
      (readUleb 4 wire).filter (fun pair => pair.1 ≤ blockLimit) := by
  have round {fuel n : Nat} {rest : List Byte} (ok : readUleb fuel wire = some (n, rest))
      (ha : n ≤ blockLimit) (f : Nat) (space : 4 ≤ f) : readUleb f wire = some (n,rest) := by
    rw [read_canonical ok]
    apply read_encode
    · have h := Nat.pow_le_pow_right (by decide : 0 < 128) space
      unfold blockLimit at ha; omega
    · omega
  have width : read32 wire = (readUleb 5 wire).filter (fun p => p.1 < 2^32) := by
    unfold read32
    rw [accumulate_eq 5 0 0 wire (by decide)]
    cases h : readUleb 5 wire with
    | none => rfl
    | some pair =>
      obtain ⟨n, tail⟩ := pair
      simp [Option.filter_some]
  rw [width]
  apply Option.ext
  rintro ⟨n, rest⟩
  simp only [Option.filter_eq_some_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨five, _⟩, capped⟩
    exact ⟨round five capped 4 (by decide), capped⟩
  · rintro ⟨four, capped⟩
    refine ⟨⟨round four capped 5 (by decide), ?_⟩, capped⟩
    unfold blockLimit at capped
    omega

open RestrictedC.Verifier.Walk (headerRules HeaderRules)

private theorem byte_masks (b : Byte) :
    b.val &&& 127 = b.val % 128 ∧ ((b.val &&& 128 = 0) ↔ b.val < 128) := by
  exact (show ∀ x : Byte, x.val &&& 127 = x.val % 128 ∧
    ((x.val &&& 128 = 0) ↔ x.val < 128) by decide +kernel) b

def readU32 (wire : List Byte) :=
  (readUleb 5 wire).filter (fun p => p.1 < 2^32)

theorem read_u32_eq (wire : List Byte) : nativeU32 wire = readU32 wire := by
  rw [nativeU32,uleb_code]
  change uleb32.loop 5 0 0 wire = _
  rw [early_width 5 0 0 wire (by decide) (by decide), accumulate_eq 5 0 0 wire (by decide)]
  unfold readU32
  cases h : readUleb 5 wire with
  | none => rfl
  | some pair => obtain ⟨n, rest⟩ := pair; simp

/-- Read the low seven bits as a pair or consume the explicit routine
count. The optional contribution has already been consumed. -/
def nativeCounts (h amount : Nat) (wire : List Byte) : Option (Compute.Header × List Byte) := do
  let declared := if amount = headerRules.sentinel then none else some amount
  if h < 63 then return (⟨h &&& 7, h >>> 3, declared⟩, wire)
  let n :: rest := wire | none
  let banks := h - 63
  if banks ≥ 8 ∨ n.val ≥ 8 ∨ (banks = 7 ∧ n.val = 7) then
    return (⟨banks, n.val, declared⟩, rest)
  else none

theorem nativeCounts_eq (h amount : Nat) (wire : List Byte) :
    nativeCounts h amount wire = readCounts h
      (if amount = headerRules.sentinel then none else some amount) wire := by
  have mask : h &&& 7 = h % 8 := Nat.and_two_pow_sub_one_eq_mod h 3
  have shift : h >>> 3 = h / 8 := Nat.shiftRight_eq_div_pow h 3
  cases wire <;> simp [nativeCounts, readCounts, mask, shift, guard, failure] <;>
    split <;> simp_all <;> split <;> rfl

def nativeHeader (wire : List Byte) : Option (Compute.Header × List Byte) := do
  let b :: rest := wire | none
  let (raw, tail) ← headerRules.contribution b.val
    (cEnumValue! "RS_BLOCK_COMPUTE_LIMIT") nativeU32 rest
  nativeCounts (b.val &&& headerRules.bankMask) raw tail

theorem read_header_eq (wire : List Byte) : nativeHeader wire = readHeader wire := by
  cases wire with
  | nil => rfl
  | cons b tail =>
    have width : nativeU32 tail = read32 tail := by
      rw [nativeU32,uleb_code]
      change uleb32.loop 5 0 0 tail = _
      rw [early_width 5 0 0 tail (by decide) (by decide)]
      unfold read32
      cases h : accumulate 5 0 0 tail with
      | none => rfl
      | some pair => obtain ⟨n, rest⟩ := pair; simp [Option.filter_some]
    simp only [nativeHeader, HeaderRules.contribution, show headerRules.bankMask = 127 from rfl,
      show headerRules.declaredBit = 128 from rfl, (byte_masks b).1, (byte_masks b).2, bind]
    unfold readHeader
    by_cases short : b.val < 128
    · simp [short, nativeCounts_eq]
    · simp only [short, if_false]
      rw [width, show 4000000 = blockLimit from rfl, capped_word_eq]
      cases p : readUleb 4 tail with
      | none => rfl
      | some pair =>
        obtain ⟨n, suffix⟩ := pair
        by_cases cap : n ≤ blockLimit
        · have distinct : n ≠ headerRules.sentinel := by
            change n ≠ 4294967295
            unfold blockLimit at cap
            omega
          simp [Option.filter_some, cap, Nat.not_lt_of_ge cap, distinct, nativeCounts_eq]
        · simp [Option.filter_some, cap, Nat.lt_of_not_ge cap]

end RegScript.Header
