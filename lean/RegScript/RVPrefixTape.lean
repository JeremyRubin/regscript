import RegScript.RVPrefixMachine
import RegScript.ZstdPrefix

/-! The scheduled branch computes six bits for each page after the
first 64. It obtains the byte count and the padding check from a single
scaled page count. -/
namespace RegScript.RVPrefix
open RV64 Zstd RestrictedC WordEncoding

theorem add_fit {x y : Nat} (h : x+y < 2^64) : add x y = x+y := Nat.mod_eq_of_lt h

theorem sub_fit {x y : Nat} (h : y ≤ x) (fits : x < 2^64) : sub x y = x-y := by
  unfold sub
  omega

theorem read {n a v : Nat} {next : Nat → Trace} {events : List Event} {result : Nat}
    (fits : v < 2^(8*n)) (tail : (next v).matches events result) :
    (Trace.read n a next).matches (.read n a v :: events) result :=
  ⟨rfl, rfl, fits, tail⟩

theorem write {n a v : Nat} {next : Trace} {events : List Event} {result : Nat}
    (tail : next.matches events result) :
    (Trace.write n a v next).matches (.write n a v :: events) result :=
  ⟨rfl, rfl, rfl, tail⟩

def value (result : Option Prefix) := (result.map Prefix.size).getD 0

def bitsFor (size : Nat) := prefixProgram.tapeBits size Native.slots Native.page

theorem big_bits {size : Nat} (big : 131072 < size) :
    bitsFor size = 6 * ((size + 2047) / 2048 - 64) := by
  change (if 131072 < size then 6 * ((size + 2048 - 1) / 2048 - 64) else 0) = _
  rw [if_pos big]
  omega

private theorem arithmetic {size : Nat} (big : 131072 < size) (cap : size ≤ 4000000) :
    let scaled := sub (slli (srlw (add size 2047) 11) 3) (slli (srlw (add size 2047) 11) 1)
    srlw (add scaled (2^64 - 377)) 3 = (bitsFor size + 7) / 8 ∧
      srlw (add scaled (2^64 - 384)) 3 = bitsFor size / 8 ∧
      scaled &&& 6 = bitsFor size % 8 := by
  let pages := (size+2047)/2048
  have calcPages : srlw (add size 2047) 11 = pages := by
    rw [add_fit (by omega), srlw, Nat.mod_eq_of_lt (by omega : size+2047 < 2^32),
      Nat.shiftRight_eq_div_pow, show 2^(11%32) = 2048 by decide, sx, if_pos (by omega)]
  have scaled : sub (slli pages 3) (slli pages 1) = 6*pages := by
    rw [slli, slli, Nat.shiftLeft_eq, Nat.shiftLeft_eq, sub]
    omega
  dsimp only
  rw [calcPages, scaled, big_bits big]
  refine ⟨?_, ?_, ?_⟩
  · rw [srlw, Nat.shiftRight_eq_div_pow, show 2^(3%32) = 8 by decide, sx, add]
    split <;> omega
  · rw [srlw, Nat.shiftRight_eq_div_pow, show 2^(3%32) = 8 by decide, sx, add]
    split <;> omega
  · rw [show 6*pages &&& 6 = 6*pages &&& ((2^3-1) &&& 6) from rfl,
      ← Nat.and_assoc, Nat.and_two_pow_sub_one_eq_mod]
    have eq : 6*pages % 2^3 = 6 * ((size + 2047) / 2048 - 64) % 8 := by omega
    rw [← eq]
    have cases : 6*pages % 2^3 = 0 ∨ 6*pages % 2^3 = 2 ∨
        6*pages % 2^3 = 4 ∨ 6*pages % 2^3 = 6 := by omega
    rcases cases with h | h | h | h <;> rw [h] <;> decide

private theorem pass {size : Nat} (cap : size ≤ 4000000) :
    addw (add 0 (2^64-1) &&& size) 0 = size := by
  rw [show add 0 (2^64-1) = 2^64-1 by decide, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (by omega), addw, Nat.mod_eq_of_lt (by omega), sx, if_pos (by omega)]
  rfl

private theorem payload_plain {size remaining : Nat} (cap : size ≤ 4000000) :
    payload rv size remaining 1 = .ret (if remaining ≠ 0 ∧ remaining ≤ size then size else 0) := by
  by_cases empty : remaining = 0
  · rw [payload, if_pos empty, if_neg (by omega)]
    rfl
  rw [payload, if_neg empty]
  change Trace.ret (addw (add (sltu size remaining &&& 1) (2^64-1) &&& size) 0) = _
  rw [sltu]
  split
  · rw [if_neg (by omega), show add (1 &&& 1) (2^64-1) = 0 by decide, Nat.zero_and]
    rfl
  · rw [if_pos (by omega), Nat.zero_and, pass cap]

private theorem payload_paged {size remaining : Nat} (cap : size ≤ 4000000) :
    payload rv size remaining 0 = .ret (if remaining = 0 then 0 else size) := by
  unfold payload
  split
  · rfl
  · change Trace.ret (addw (add (sltu size remaining &&& 0) (2^64-1) &&& size) 0) = _
    rw [Nat.and_zero, pass cap]

theorem plain {size : Nat} (tail : List Byte) (pos : size ≠ 0) (small : size ≤ 131072) :
    payload rv size tail.length 1 = .ret (value (Native.finishPrefix size tail)) := by
  rw [payload_plain (by omega)]
  have noTape : bitsFor size = 0 := by
    change (if 131072 < size then _ else 0) = _
    rw [if_neg (by omega)]
  unfold bitsFor at noTape
  have cap : size ≤ Native.maximum := by change size ≤ 4000000; omega
  have resident : size ≤ Native.slots * Native.page := small
  simp [Native.finishPrefix, value, noTape, cap, pos, resident, PrefixProgram.tapeBytes,
    show prefixProgram.byteBits = 8 by rfl, guard]
  split <;> simp_all <;> rfl

def lastByte (tail : List Byte) (bits : Nat) := (tail[bits/8]?.getD 0).toNat

private theorem paged_result {size : Nat} (tail : List Byte)
    (big : 131072 < size) (cap : size ≤ 4000000) :
    let bits := bitsFor size
    let n := (bits+7)/8
    value (Native.finishPrefix size tail) =
      if tail.length < n then 0 else
      if bits%8 ≠ 0 ∧ lastByte tail bits >>> (bits%8) ≠ 0 then 0 else
      if tail.length - n = 0 then 0 else size := by
  dsimp only
  generalize hbits : bitsFor size = bits
  generalize hn : (bits+7)/8 = n
  have large : ¬size ≤ Native.slots * Native.page := Nat.not_le.mpr big
  have valid : size ≠ 0 ∧ size ≤ Native.maximum := ⟨by omega, cap⟩
  have count : prefixProgram.tapeBytes bits = n := hn
  unfold Native.finishPrefix
  rw [guard, if_pos valid]
  simp only [value,
    show prefixProgram.tapeBits size Native.slots Native.page = bits from hbits, count,
    show prefixProgram.byteBits = 8 by rfl, guard, List.length_drop, large]
  by_cases enough : n ≤ tail.length
  · have lengthOk : ¬tail.length < n := by omega
    by_cases pad : bits%8 = 0
    · simp [pad, enough, lengthOk]
      split <;> simp_all <;> rfl
    have room : bits/8 < n := by omega
    have atByte : bits/8 < tail.length := by omega
    have readLast : (tail.take n)[bits/8]? = some tail[bits/8] := by
      rw [getElem?_pos _ _ (by rw [List.length_take]; omega), List.getElem_take]
    have last : tail[bits/8]? = some tail[bits/8] := getElem?_pos tail _ atByte
    by_cases padding : tail[bits/8].toNat >>> (bits%8) = 0 <;>
      by_cases empty : tail.length - n = 0 <;>
      simp [lastByte, readLast, last, enough, lengthOk, pad, padding, empty] <;> rfl
  · simp [enough, show tail.length < n by omega]
    rfl

/-- Schedule reads and writes after the caller has cleared the tape
pointer. A truncated schedule leaves it cleared. Invalid padding is
detected after the cursor and tape pointer have been updated. -/
def scheduleEvents (ptr tape base size : Nat) (tail : List Byte) : List Event :=
  let bits := bitsFor size
  let n := (bits+7)/8
  if tail.length < n then [] else
    .read 8 ptr base :: .write 8 ptr (base+n) :: .write 8 (ptr+8) (tail.length-n) ::
    .write 8 tape base ::
    if bits%8 = 0 then [] else [.read 1 (base+bits/8) (lastByte tail bits)]

private theorem shift_byte {b pad : Nat} (byte : b < 256) (small : pad < 8) :
    srlw b pad = b >>> pad := by
  have := Nat.shiftRight_le b pad
  rw [srlw, Nat.mod_eq_of_lt (by omega : b < 2^32),
    Nat.mod_eq_of_lt (by omega : pad < 32), sx, if_pos (by omega)]

theorem scheduled_eq {ptr tape base size : Nat} (tail : List Byte)
    (record : ptr+16 ≤ 2^64) (out : tape+8 ≤ 2^64)
    (pos : base ≠ 0) (room : base + tail.length < 2^64)
    (big : 131072 < size) (cap : size ≤ 4000000) :
    (scheduled rv ptr tape size tail.length).matches (scheduleEvents ptr tape base size tail)
      (value (Native.finishPrefix size tail)) := by
  let bits := bitsFor size
  let n := (bits+7)/8
  obtain ⟨bytes, last, pad⟩ := arithmetic big cap
  have ptrEq : add ptr 0 = ptr := add_fit (by omega : ptr+0 < 2^64)
  have outEq : add tape 0 = tape := add_fit (by omega : tape+0 < 2^64)
  rw [paged_result tail big cap]
  simp only [scheduled, scheduleEvents, show rv.plus = add by rfl, show rv.left = slli by rfl,
    show rv.minus = sub by rfl, show rv.mask = (· &&& ·) by rfl, show rv.shift = srlw by rfl,
    bytes, last, pad, ptrEq, outEq,
    add_fit (by omega : ptr+8 < 2^64)]
  by_cases short : tail.length < n
  · rw [if_pos short, if_pos short, if_pos short]; rfl
  rw [if_neg short, if_neg short, if_neg short]
  apply read (by omega : base < 2^64)
  rw [add_fit (by omega : base+n < 2^64), sub_fit (by omega : n ≤ tail.length) (by omega)]
  apply write
  apply write
  apply write
  rw [if_neg pos]
  by_cases aligned : bits%8 = 0
  · rw [if_pos aligned, if_pos aligned, if_neg (by simp [aligned] :
        ¬(bits%8 ≠ 0 ∧ lastByte tail bits >>> (bits%8) ≠ 0)),
      aligned, payload_paged cap]
    rfl
  rw [if_neg aligned, if_neg aligned, add_fit (by omega : base+bits/8 < 2^64),
    add_fit (by omega : base+bits/8+0 < 2^64), Nat.add_zero]
  have byte : lastByte tail bits < 256 := BitVec.isLt _
  apply read byte
  rw [shift_byte byte (by omega : bits%8 < 8)]
  by_cases good : lastByte tail bits >>> (bits%8) = 0
  · rw [if_neg (fun bad => bad good), if_neg (fun bad => bad.2 good), good, payload_paged cap]
    rfl
  · rw [if_pos good, if_pos ⟨aligned, good⟩]
    rfl

end RegScript.RVPrefix
