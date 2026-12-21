import RegScript.RV64
import RegScript.RVLeaves
import RegScript.ZstdPrimitives
import RegScript.ZstdWord

/-! The RV64 reverse reader uses a byte loop up to seven bytes and
eight independent byte loads for longer inputs. Check both against
the generated Zstd lookahead, including the zero-length case. -/
namespace RegScript.RVZstd
open RV64 Zstd RestrictedC

section Machine
variable (m : Alu)

def alignWord (left word : Nat) : Trace :=
  .ret (m.left word (m.mask (m.subWord 0 left) 7 % 64))

/-- Seven iterations fit the full path. The remaining four instructions
would start one more iteration if the seventh back edge were taken. -/
private def short (left stop : Nat) : Nat → Nat → Nat → Trace
  | 0, p, _ => .read 1 (m.plus p 0) fun _ => .fault
  | fuel+1, p, word =>
    .read 1 (m.plus p 0) fun b =>
      let next := m.plus p 1
      let value := m.join (m.left b 56) (m.right word 8)
      if next ≠ stop then short left stop fuel next value else alignWord m left value

def assemble (a b c d e f g h : Nat) :=
  let lo := m.join (m.join (m.left b 8) a) (m.join (m.left c 16) (m.left d 24))
  let mid := m.join (m.join (m.left e 32) (m.left f 40)) (m.left g 48)
  m.join (m.join lo mid) (m.left h 56)

private def wide (left stop : Nat) : Trace :=
  .read 1 (m.plus stop (2^64-8)) fun a =>
  .read 1 (m.plus stop (2^64-7)) fun b =>
  .read 1 (m.plus stop (2^64-6)) fun c =>
  .read 1 (m.plus stop (2^64-5)) fun d =>
  .read 1 (m.plus stop (2^64-4)) fun e =>
  .read 1 (m.plus stop (2^64-3)) fun f =>
  .read 1 (m.plus stop (2^64-2)) fun g =>
  .read 1 (m.plus stop (2^64-1)) fun h =>
    alignWord m left (assemble m a b c d e f g h)

private def lookEffects (ptr : Nat) : Trace :=
  .read 4 (m.plus ptr 8) fun bits =>
    let left := m.signed 32 bits
    let rounded := m.addWord left 7
    let n := m.shift rounded 3
    if m.plus 0 63 ≥ rounded then
      if rounded ≥ m.plus 0 8 then
        .read 8 (m.plus ptr 0) fun base => short m left (m.plus base n) 7 base (m.plus 0 0)
      else alignWord m left (m.plus 0 0)
    else .read 8 (m.plus ptr 0) fun base => wide m left (m.plus base n)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem execLook (r : Registers) :
    run m (load lookBytes 0) 56 0 r = lookEffects m (r 10) := by rfl

end Machine

theorem rounded {left : Nat} (fits : left + 7 < 2^32) :
    addw (sx 32 left) 7 = sx 32 (left+7) ∧
    srlw (sx 32 (left+7)) 3 = (left+7) / 8 ∧
    (63 ≥ sx 32 (left+7) ↔ (left+7) / 8 < 8) ∧
    (sx 32 (left+7) ≥ 8 ↔ (left+7) / 8 > 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold addw
    congr 1
    rw [sx]
    split <;> omega
  · rw [srlw, Nat.shiftRight_eq_div_pow, show 2^(3 % 32) = 8 by decide, sx, sx]
    split <;> split <;> omega
  · rw [sx]; split <;> omega
  · rw [sx]; split <;> omega

theorem align_eq {left : Nat} (fits : left + 7 < 2^32) (word : Nat) :
    alignWord rv (sx 32 left) word = .ret (slli word (lookProgram.padding left)) := by
  have pad : (subw 0 (sx 32 left) &&& 7) % 64 = lookProgram.padding left := by
    change _ = ((2^32 - left % 2^32) % 2^32) &&& 7
    rw [show (7 : Nat) = 2^3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_two_pow_sub_one_eq_mod, subw, sx, sx]
    split <;> split <;> omega
  change Trace.ret (slli word ((subw 0 (sx 32 left) &&& 7) % 64)) = _
  rw [pad]

theorem byte_shift (input : ByteArray) (i : Nat) {bits : Nat} (h : bits ≤ 56) :
    slli (byteAt input i) bits = byteAt input i <<< bits := by
  apply Nat.mod_eq_of_lt
  rw [Nat.shiftLeft_eq]
  have upper := Nat.mul_lt_mul_of_pos_right (UInt8.toNat_lt (input[i]?.getD 0))
      (Nat.two_pow_pos bits)
  rw [← Nat.pow_add] at upper
  exact Nat.lt_of_lt_of_le upper (Nat.pow_le_pow_right (by decide) (by omega))

theorem assemble_eq (input : ByteArray) (p : Nat) :
    assemble rv (byteAt input p) (byteAt input (p+1)) (byteAt input (p+2)) (byteAt input (p+3))
      (byteAt input (p+4)) (byteAt input (p+5)) (byteAt input (p+6)) (byteAt input (p+7)) =
      little input p 4 ||| (little input (p+4) 4 <<< 32) := by
  have word (a b c d : Nat) : Native.le32 a b c d =
      a ||| (b <<< 8) ||| ((c ||| (d <<< 8)) <<< 16) := rfl
  rw [← Native.le32_little, ← Native.le32_little, word, word]
  simp (disch := decide) only [assemble, rv, byte_shift]
  rw [Nat.or_comm (byteAt input (p+1) <<< 8)]
  simp only [Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add, Nat.or_assoc]

private def reads (input : ByteArray) (base : Nat) : Nat → Nat → List Event
  | _, 0 => []
  | i, n+1 => .read 1 (base+i) (byteAt input i) :: reads input base (i+1) n

private theorem wide_eq (input : ByteArray) {left base n : Nat} (fits : left+7 < 2^32)
    (enough : 8 ≤ n) (room : base+n ≤ 2^64) :
    (wide rv (sx 32 left) (add base n)).matches (reads input base (n-8) 8)
      (slli (little input (n-8) 4 ||| (little input (n-8+4) 4 <<< 32)) (lookProgram.padding left)) := by
  have addr (i : Nat) (small : i < 8) :
      add (add base n) (2^64 - (8-i)) = base + (n-8+i) := by
    unfold add
    omega
  have byte (i : Nat) : byteAt input i < 256 := UInt8.toNat_lt _
  unfold wide
  simp only [reads, Trace.matches, Trace.reaches, true_and, show rv.plus = add by rfl]
  refine ⟨addr 0 (by decide), byte _, addr 1 (by decide), byte _,
    addr 2 (by decide), byte _, addr 3 (by decide), byte _,
    addr 4 (by decide), byte _, addr 5 (by decide), byte _,
    addr 6 (by decide), byte _, addr 7 (by decide), byte _, ?_⟩
  rw [align_eq fits, Trace.reaches, ← assemble_eq]

private theorem short_eq (input : ByteArray) {left base n i remain fuel : Nat}
    (fits : left+7 < 2^32) (room : base+n ≤ 2^64)
    (total : i+remain = n) (nonempty : 0 < remain) (enough : remain ≤ fuel) :
    (short rv (sx 32 left) (add base n) fuel (base+i)
      (lookProgram.short (byteAt input) i)).matches (reads input base i remain)
      (slli (lookProgram.short (byteAt input) n) (lookProgram.padding left)) := by
  induction fuel generalizing i remain with
  | zero => omega
  | succ fuel ih =>
    cases remain with
    | zero => omega
    | succ remain =>
      rw [short, reads, Trace.matches, Trace.reaches]
      refine ⟨rfl, Nat.mod_eq_of_lt (by omega : base+i+0 < 2^64), UInt8.toNat_lt _, ?_⟩
      have step :
          rv.join (rv.left (byteAt input i) 56) (rv.right (lookProgram.short (byteAt input) i) 8) =
          lookProgram.short (byteAt input) (i+1) := by
        change slli (byteAt input i) 56 ||| (lookProgram.short (byteAt input) i >>> 8) = _
        rw [byte_shift _ _ (by decide), Nat.or_comm]
        rfl
      rw [step]
      by_cases last : remain = 0
      · have stop : rv.plus (base+i) 1 = add base n := by
          change add _ _ = _
          rw [show n = i+1 by omega, add, add, Nat.add_assoc]
        rw [if_neg (fun ne => ne stop), last, reads, align_eq fits, Trace.reaches,
          show i+1 = n by omega]
      · have next : rv.plus (base+i) 1 = base+(i+1) := by
          change add _ _ = _
          rw [add, Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
        rw [next, if_pos (by unfold add; omega : base+(i+1) ≠ add base n)]
        exact ih (by omega) (by omega) (by omega)

/-- The base address is fetched only when a byte will be consumed. -/
def lookEvents (input : ByteArray) (ptr base left : Nat) :=
  let n := (left+7) / 8
  .read 4 (ptr+8) left ::
    if n = 0 then [] else
      .read 8 ptr base :: reads input base (n-8) (min n 8)

/-- The register result is the value used by the verified field reader.
The proof permits the address immediately after the buffer to wrap. -/
theorem call_look (r : Registers) (input : ByteArray) {ptr base left : Nat}
    (record : ptr+16 ≤ 2^64) (buffer : base+input.size ≤ 2^64)
    (backed : left ≤ 8*input.size) (fits : left+7 < 2^32) :
    (call lookBytes 56 ptr (r 11) r).matches (lookEvents input ptr base left) (look input left) := by
  rw [call, execLook]
  let n := (left+7) / 8
  let word := if n ≥ 8 then little input (n-8) 4 ||| (little input (n-8+4) 4 <<< 32)
    else lookProgram.short (byteAt input) n
  change (lookEffects rv ptr).matches (lookEvents input ptr base left)
    (slli word (lookProgram.padding left))
  rw [lookEffects, lookEvents, Trace.matches, Trace.reaches]
  refine ⟨rfl, Nat.mod_eq_of_lt (by omega : ptr+8 < 2^64), by omega, ?_⟩
  obtain ⟨round, size, small, positive⟩ := rounded fits
  have addr : rv.plus ptr 0 = ptr := Nat.mod_eq_of_lt (by omega : ptr+0 < 2^64)
  have room : base+n ≤ 2^64 := by omega
  simp only [show rv.signed = sx by rfl, show rv.addWord = addw by rfl,
    show rv.shift = srlw by rfl, round, size, addr, show rv.plus 0 63 = 63 by rfl,
    show rv.plus 0 8 = 8 by rfl, small, positive, show rv.plus 0 0 = 0 by rfl]
  by_cases tiny : n < 8
  · have skip : ¬n ≥ 8 := by omega
    rw [if_pos tiny]
    by_cases empty : n = 0
    · rw [if_neg (by omega : ¬n > 0), if_pos empty, align_eq fits, Trace.reaches]
      unfold word
      rw [if_neg skip, empty]
      rfl
    · rw [if_pos (by omega : n > 0), if_neg empty, Trace.reaches]
      refine ⟨rfl, rfl, by omega, ?_⟩
      unfold word
      rw [if_neg skip, show n-8 = 0 by omega, Nat.min_eq_left (by omega : n ≤ 8)]
      exact short_eq (i := 0) (fuel := 7) input fits room (by omega) (by omega) (by omega)
  · rw [if_neg tiny, if_neg (by omega : n ≠ 0), Trace.reaches]
    refine ⟨rfl, rfl, by omega, ?_⟩
    unfold word
    rw [if_pos (by omega : n ≥ 8), Nat.min_eq_right (by omega : 8 ≤ n)]
    exact wide_eq input fits (by omega) room

end RegScript.RVZstd
