import RegScript.RV64
import RegScript.RVLeaves
import RegScript.ZstdNativeOutput

/-! The RV64 implementation of `advance` either returns directly or
tail-calls the page visitor. This proof ends at that transfer. -/
namespace RegScript.RVAdvance
open RV64
open RestrictedC (advanceProgram AdvanceProgram)
open Zstd.Native (page advance_start)

private def transfer (m : Alu) (regs : Registers) (out visitor pos stop : Nat) : Trace :=
  let first := m.mask pos (2^64-2048)
  .read 8 (m.plus out 152) fun current =>
  .read 8 (m.plus out 168) fun arg =>
  let length := m.subWord stop first
  let r := put (put (put regs 13 first) 12 current) 10 arg
  let r := put (put r 14 (m.left first 32)) 13 length
  let r := put r 11 (m.right (m.left first 32) 32)
  let r := put (put r 13 (m.left length 32)) 13 (m.right (m.left length 32) 32)
  .tail (m.mask visitor (2^64-2)) r

private def effects (m : Alu) (regs : Registers) (out n : Nat) : Trace :=
  .read 4 (m.plus out 8) fun old =>
  .read 8 (m.plus out 160) fun visitor =>
  let pos := m.signed 32 old
  let stop := m.addWord pos n
  .write 4 (m.plus out 8) (m.low stop) <|
    if visitor = 0 then .ret out else
    let low := m.mask stop 2047
    let r := put (put (put (put regs 12 pos) 6 visitor) 11 stop) 13 low
    if low = 0 then transfer m r out visitor pos stop else
    .read 4 (m.plus out 12) fun size =>
    if stop ≠ m.signed 32 size then .ret out else
    transfer m (put r 13 (m.signed 32 size)) out visitor pos stop

private theorem execute (m : Alu) (r : Registers) :
    run m (load advanceBytes 0) 18 0 r = effects m r (r 10) (r 11) := by rfl

private theorem mask (x k n : Nat) (fits : x < 2^(n+k)) :
    x &&& ((2^n - 1) <<< k) = x / 2^k * 2^k := by
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases low : i < k
  · simp [Nat.not_le.mpr low]
  have hi : k ≤ i := by omega
  rw [Nat.add_sub_of_le hi]
  by_cases high : n+k ≤ i
  · have empty : x < 2^i := Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) high)
    simp [Nat.testBit_lt_two_pow empty]
  · simp [hi, show i-k < n by omega]

private theorem aligned (x : Nat) (fits : x < 2^64) (ptr : x % 4 = 0) :
    (x &&& (2^64-2)) = x := by
  rw [show 2^64-2 = (2^63-1) <<< 1 by decide, mask _ _ _ fits]
  omega

private theorem start_eq (pos : UInt32) :
    (pos.toNat &&& (2^64-2048)) = advanceProgram.start page pos := by
  have := pos.toNat_lt
  rw [show 2^64-2048 = (2^53-1) <<< 11 by decide, mask _ _ _ (by omega), advance_start]
  rfl

private theorem zero_extend (x : Nat) (small : x < 2^32) :
    (slli x 32 >>> 32) = x := by
  rw [slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem add_pos (x y : Nat) (fits : x+y < 2^31) :
    addw (sx 32 x) y = x+y := by
  have small : x < 2^(32-1) := by omega
  rw [addw, sx, sx, if_pos small, Nat.mod_eq_of_lt (by omega), if_pos fits]

private theorem sub_pos (x y : Nat) (le : y ≤ x) (fits : x < 2^31) :
    subw x y = x-y := by
  have mod : (x + 2^64 - y) % 2^32 = x-y := by omega
  rw [subw, sx, mod, if_pos (by omega)]

/-- With no callback, a0 still contains the output object. A tail
transfer preserves ra and passes the context, start, current buffer
and length in a0 through a3. -/
def finish (out visitor arg current ra : Nat) (visit : Option (Nat × Nat)) : Trace → Prop
  | .ret value => visit = none ∧ value = out
  | .tail target r =>
    target = visitor ∧ r 1 = ra ∧ r 10 = arg ∧ r 12 = current ∧ visit = some (r 11, r 13)
  | _ => False

private def arguments (out arg current : Nat) : List Event :=
  [.read 8 (out+152) current, .read 8 (out+168) arg]

private theorem transfer_ok (regs : Registers) (out visitor arg current : Nat)
    (pos : UInt32) (stop : Nat) (obj : out + 176 ≤ 2^64)
    (target : visitor < 2^64) (ptr : visitor % 4 = 0)
    (ctx : arg < 2^64) (buf : current < 2^64)
    (moves : pos.toNat ≤ stop) (fits : stop < 2^31) :
    let first := advanceProgram.start page pos
    (transfer rv regs out visitor pos.toNat stop).reaches (arguments out arg current)
      (finish out visitor arg current (regs 1) (some (first, stop-first))) := by
  have prev : advanceProgram.start page pos ≤ stop := by
    rw [advance_start]
    exact Nat.le_trans (Nat.div_mul_le_self _ _) moves
  have sub := sub_pos _ _ prev fits
  have zero := zero_extend (advanceProgram.start page pos) (by omega)
  have count := zero_extend (stop-advanceProgram.start page pos) (by omega)
  dsimp only
  rw [transfer, arguments, Trace.reaches, Trace.reaches, Trace.reaches]
  refine ⟨rfl, Nat.mod_eq_of_lt (by omega), buf, rfl, Nat.mod_eq_of_lt (by omega), ctx, ?_⟩
  simp only [finish, rv, aligned _ target ptr, start_eq, sub, zero, count]
  simp [put]

def events (out visitor arg current : Nat) (pos : UInt32) (n size : Nat) :=
  let stop := pos.toNat+n
  let visit := advanceProgram.visit page pos n size (visitor != 0)
  [.read 4 (out+8) pos.toNat, .read 8 (out+160) visitor, .write 4 (out+8) stop] ++
    (if visitor != 0 && stop % page != 0 then [.read 4 (out+12) size] else []) ++
    (if visit.isSome then arguments out arg current else [])

/-- Every call updates pos. The size field is read only for an
enabled visitor away from a page boundary. Z16 limits the entire
output to 4,000,000 bytes, so the signed word loads are exact. -/
theorem call_advance (regs : Registers) (out visitor arg current : Nat)
    (pos : UInt32) (n size : Nat) (obj : out + 176 ≤ 2^64)
    (target : visitor < 2^64) (ptr : visitor % 4 = 0)
    (ctx : arg < 2^64) (buf : current < 2^64)
    (space : pos.toNat + n ≤ size) (limit : size < 2^31) :
    (call advanceBytes 18 out n regs).reaches
      (events out visitor arg current pos n size)
      (finish out visitor arg current (regs 1)
        (advanceProgram.visit page pos n size (visitor != 0))) := by
  let stop := pos.toNat+n
  have fits : stop < 2^31 := Nat.lt_of_le_of_lt space limit
  have next : rv.addWord (rv.signed 32 pos.toNat) n = stop := add_pos _ _ fits
  have old : rv.signed 32 pos.toNat = pos.toNat := if_pos (by change pos.toNat < 2^31; omega)
  have low : rv.low stop = stop := Nat.mod_eq_of_lt (by omega)
  have bits : rv.mask stop 2047 = stop % page := Nat.and_two_pow_sub_one_eq_mod stop 11
  have visit : advanceProgram.visit page pos n size (visitor != 0) =
      if visitor ≠ 0 ∧ (stop % page = 0 ∨ stop = size) then
        some (advanceProgram.start page pos, stop-advanceProgram.start page pos) else none := by
    simp [AdvanceProgram.visit, stop, advanceProgram, bne_iff_ne]
  rw [call, execute]
  change (effects rv (put (put regs 10 out) 11 n) out n).reaches _ _
  simp only [events, visit, List.cons_append, List.nil_append, Bool.and_eq_true, bne_iff_ne]
  rw [effects, Trace.reaches, Trace.reaches, Trace.reaches]
  refine ⟨rfl, Nat.mod_eq_of_lt (by omega), pos.toNat_lt, rfl, Nat.mod_eq_of_lt (by omega),
    target, rfl, Nat.mod_eq_of_lt (by omega), by rw [next, low], ?_⟩
  simp only [next, bits]
  simp only [old, stop]
  by_cases enabled : visitor = 0
  · simp [enabled, Trace.reaches, finish]
  have done (r : Registers) := transfer_ok r out visitor arg current pos stop obj target ptr
    ctx buf (by omega) fits
  by_cases boundary : (pos.toNat+n) % page = 0
  · simp only [enabled, boundary, ne_eq, not_false_eq_true, not_true, true_or,
      true_and, ↓reduceIte, Option.isSome_some, List.nil_append]
    exact done _
  simp only [enabled, boundary, ne_eq, not_false_eq_true, false_or, true_and, ↓reduceIte,
    List.cons_append, List.nil_append]
  rw [Trace.reaches]
  refine ⟨rfl, Nat.mod_eq_of_lt (by omega), by omega, ?_⟩
  have endOfOutput : rv.signed 32 size = size := if_pos limit
  rw [endOfOutput]
  by_cases last : pos.toNat+n = size
  · simp only [if_neg (show ¬ ¬pos.toNat+n = size from fun h => h last), if_pos last,
      Option.isSome_some, ↓reduceIte]
    exact done _
  · simp [last, Trace.reaches, finish]

end RegScript.RVAdvance
