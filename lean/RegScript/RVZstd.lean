import RegScript.RV64
import RegScript.RVLeaves
import RegScript.ZstdPrimitives
import RegScript.ZstdWord

/-! The RV64 calling convention sign-extends a scalar uint32_t in a
register, including the return value of le32. Addresses are those of
the actual loads, in compiler order, even for unaligned byte strings. -/
namespace RegScript.RVZstd
open RV64 Zstd RestrictedC

private theorem add_eq {a b : Nat} (fits : a + b < 2^64) : add a b = a + b :=
  Nat.mod_eq_of_lt fits

private theorem shift8 {b : Nat} (hb : b < 256) : slli b 8 = b <<< 8 := by
  unfold slli
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]

private theorem exec16 (m : Alu) (r : Registers) :
    run m (load le16Bytes 0) 5 0 r =
      .read 1 (m.plus (r 10) 1) fun b =>
      .read 1 (m.plus (r 10) 0) fun a => .ret (m.join (m.left b 8) a) := by rfl

theorem call_le16 (r : Registers) {p a b : Nat} (room : p + 2 ≤ 2^64)
    (ha : a < 256) (hb : b < 256) :
    (call le16Bytes 5 p (r 11) r).matches
      [.read 1 (p+1) b, .read 1 p a] (Native.le16 a b) := by
  rw [call, exec16]
  change (Trace.read 1 (add p 1) fun y =>
    .read 1 (add p 0) fun x => .ret (slli y 8 ||| x)).matches _ _
  simp only [Trace.matches, Trace.reaches, true_and, shift8 hb, add_eq (by omega : p + 0 < 2^64), Nat.add_zero]
  exact ⟨add_eq (by omega), hb, ha, Nat.or_comm ..⟩

private theorem execMin (m : Alu) (r : Registers) :
    run m (load smallerBytes 0) 3 0 r =
      if r 10 < r 11 then .ret (r 10) else .ret (m.plus (r 11) 0) := by rfl

theorem call_smaller (r : Registers) {a b : Nat} (ha : a < 2^32) (hb : b < 2^32) :
    (call smallerBytes 3 (sx 32 a) (sx 32 b) r).matches [] (sx 32 (Native.smaller a b)) := by
  rw [call, execMin]
  change (if sx 32 a < sx 32 b then Trace.ret (sx 32 a) else .ret (add (sx 32 b) 0)).matches _ _
  have order : sx 32 a < sx 32 b ↔ a < b := by unfold sx; split <;> split <;> omega
  have fits : sx 32 b + 0 < 2^64 := by unfold sx; split <;> omega
  rw [add_eq fits, Nat.add_zero, Native.smaller_eq]
  simp only [order]
  split
  · next lt => rw [Nat.min_eq_left (by omega)]; rfl
  · next ge => rw [Nat.min_eq_right (by omega)]; rfl

private theorem mergeTop {x d : Nat} (hx : x < 2^24) :
    x ||| sx 32 (d <<< 24) = sx 32 (x + d * 2^24) := by
  rw [Nat.or_comm]
  by_cases top : d < 128
  · have fits : d <<< 24 < 2^(32-1) := by rw [Nat.shiftLeft_eq]; omega
    rw [sx, if_pos fits, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq,
      sx, if_pos (by omega)]
    omega
  · have extended : sx 32 (d <<< 24) = (2^40 - 256 + d) <<< 24 := by
      rw [sx, Nat.shiftLeft_eq, Nat.shiftLeft_eq, if_neg (by omega)]
      omega
    rw [extended, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq, sx, if_neg (by omega)]
    omega

theorem pack32 {a b c d : Nat} (ha : a < 256) (hb : b < 256)
    (hc : c < 256) (hd : d < 256) :
    (slli b 8 ||| a) ||| (slli c 16 ||| sx 32 ((d <<< 24) % 2^32)) =
      sx 32 (Native.le32 a b c d) := by
  have h16 := Native.le16_lt ha hb
  have h8 : b <<< 8 ||| a = Native.le16 a b := Nat.or_comm ..
  have h24 : d <<< 24 < 2^32 := by rw [Nat.shiftLeft_eq]; omega
  have c16 : slli c 16 = c <<< 16 :=
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  rw [shift8 hb, h8, c16, Nat.mod_eq_of_lt h24, ← Nat.or_assoc,
    Nat.or_comm (Native.le16 a b), ← Nat.shiftLeft_add_eq_or_of_lt h16,
    Nat.shiftLeft_eq, mergeTop (by omega), Native.le32_eq ha hb hc, Native.le16_eq ha]
  congr 1
  omega

private def read32 (m : Alu) (p : Nat) : Trace :=
  .read 1 (m.plus p 1) fun b =>
  .read 1 (m.plus p 3) fun d =>
  .read 1 (m.plus p 2) fun c =>
  .read 1 (m.plus p 0) fun a =>
    .ret (m.join (m.join (m.left b 8) a) (m.join (m.left c 16) (m.leftWord d 24)))

private theorem exec32 (m : Alu) (r : Registers) :
    run m (load le32Bytes 0) 11 0 r = read32 m (r 10) := by rfl

theorem call_le32 (r : Registers) {p a b c d : Nat} (room : p + 4 ≤ 2^64)
    (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    (call le32Bytes 11 p (r 11) r).matches
      [.read 1 (p+1) b, .read 1 (p+3) d, .read 1 (p+2) c, .read 1 p a]
      (sx 32 (Native.le32 a b c d)) := by
  rw [call, exec32]
  change (read32 rv p).matches _ _
  simp only [read32, Trace.matches, Trace.reaches, true_and, rv]
  refine ⟨add_eq (by omega), hb, add_eq (by omega), hd, add_eq (by omega),
    hc, add_eq (b := 0) (by omega), ha, ?_⟩
  have top : sllw d 24 = sx 32 ((d <<< 24) % 2^32) := by
    unfold sllw slli
    rw [Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64)]
  rw [top]
  exact pack32 ha hb hc hd

private def takeEffects (m : Alu) (ptr n : Nat) : Trace :=
  .read 8 (m.plus ptr 8) fun left =>
    if left ≥ n then
      .read 8 (m.plus ptr 0) fun start =>
        let base := m.plus ptr 0
        .write 8 (m.plus base 0) (m.plus start n) <|
        .write 8 (m.plus base 8) (m.minus left n) (.ret start)
    else .ret (m.plus 0 0)

private theorem execTake (m : Alu) (r : Registers) :
    run m (load takeBytes 0) 9 0 r = takeEffects m (r 10) (r 11) := by rfl

/-- On failure the machine reads only the remaining count. On success
it writes both updated fields of Input and returns the old pointer.
The buffer bound includes the representable one-past pointer. -/
theorem call_take (r : Registers) {ptr n start left : Nat}
    (record : ptr + 16 ≤ 2^64) (buffer : start + left < 2^64) :
    let machine := call takeBytes 9 ptr n r
    let check := Event.read 8 (ptr+8) left
    match runInput n Native.inputOps start left none with
    | none => machine.matches [check] 0
    | some (p, next, remaining) =>
      machine.matches [check, .read 8 ptr start, .write 8 ptr next, .write 8 (ptr+8) remaining] p := by
  rw [call, execTake, Native.take_cursor]
  have addr := add_eq (by omega : ptr + 8 < 2^64)
  have base : add ptr 0 = ptr := add_eq (by omega : ptr + 0 < 2^64)
  by_cases fail : n > left
  · rw [if_pos fail]
    change (takeEffects rv ptr n).matches [.read 8 (ptr+8) left] 0
    have small : ¬left ≥ n := by omega
    simp only [takeEffects, rv, Trace.matches, Trace.reaches, small, if_false, addr, true_and]
    exact ⟨by omega, rfl⟩
  · rw [if_neg fail]
    change (takeEffects rv ptr n).matches
      [.read 8 (ptr+8) left, .read 8 ptr start, .write 8 ptr (start+n),
       .write 8 (ptr+8) (left-n)] start
    have ok : left ≥ n := by omega
    simp only [takeEffects, rv, Trace.matches, Trace.reaches, ok, if_true, addr, base, true_and, and_true]
    refine ⟨by omega, by omega, add_eq (by omega), ?_⟩
    rw [sub, show left + 2^64 - n = left - n + 2^64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

private def fieldEffects (m : Alu) (ptr width : Nat) : Trace :=
  .read 8 (m.plus ptr 0) fun word =>
    let shift := m.subWord (m.plus 0 63) width
    let value := m.right (m.right word 1) (shift % 64)
    .write 8 (m.plus ptr 0) (m.left word (width % 64))
      (.ret (m.plus (m.addWord value 0) 0))

private theorem execField (m : Alu) (r : Registers) :
    run m (load zstdFieldBytes 0) 10 0 r = fieldEffects m (r 10) (r 11) := by rfl

/-- Even at width zero the two successive right shifts in the generated
program are valid, and the machine writes back the unmodified word. -/
theorem call_field (r : Registers) {ptr word width : Nat} (record : ptr + 8 ≤ 2^64)
    (fits : word < 2^64) (small : width ≤ 32) :
    let (value, next) := fieldProgram.eval word width
    (call zstdFieldBytes 10 ptr width r).matches
      [.read 8 ptr word, .write 8 ptr next] (sx 32 value) := by
  rw [call, execField]
  change (fieldEffects rv ptr width).matches
    [.read 8 ptr word, .write 8 ptr (slli word width)]
    (sx 32 ((word >>> 1) >>> (63 - width)))
  have base : add ptr 0 = ptr := add_eq (by omega : ptr + 0 < 2^64)
  have amount : subw (add 0 63) width = 63 - width := by
    rw [show add 0 63 = 63 by decide, subw, show 63 + 2^64 - width = 63 - width + 2^64 by omega,
      Nat.add_mod, show 2^64 % 2^32 = 0 by decide, Nat.add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega), sx, if_pos (by omega)]
  have size : (word >>> 1) >>> (63 - width) < 2^32 := (field_bounds fits small).2.2.2.2.1
  simp only [fieldEffects, rv, Trace.matches, Trace.reaches, base, amount, true_and,
    Nat.mod_eq_of_lt (show width < 64 by omega), Nat.mod_eq_of_lt (show 63 - width < 64 by omega),
    addw, Nat.add_zero, Nat.mod_eq_of_lt size]
  refine ⟨fits, ?_⟩
  apply Nat.mod_eq_of_lt
  unfold sx
  split <;> omega

end RegScript.RVZstd
