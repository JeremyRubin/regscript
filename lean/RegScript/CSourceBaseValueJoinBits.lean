import RegScript.CSourceBaseValueSum
import RegScript.CValueJoinBits

namespace RegScript.CSource.BaseValue
open VM MixedExec

private def readLines (shift : Nat) := [
  "static uint64_t read_uint(RsSpan bytes) {", "    uint64_t value = 0;",
  "    for (size_t i = 0; i < bytes.len; ++i)",
  "        value = (value << " ++ toString shift ++ ") | bytes.data[i];",
  "    return value;", "}"]

private def readBody : {n : Nat // (cHandlerLines! "values.c" "read_uint") = readLines n} :=
  ⟨8, by decide +kernel⟩

private def readUint (bs : Bytes) : UInt64 :=
  bs.foldl (fun acc b => (acc <<< readBody.val.toUInt64) ||| b.toUInt64) 0

private theorem readUint_eq (bs : Bytes) (short : bs.length ≤ 8) :
    (readUint bs).toNat = unsigned bs := by
  have step (w : UInt64) (b : UInt8) : (w <<< (8 : UInt64)) ||| b.toUInt64 = w * 256 + b.toUInt64 := by
    have low : b.toNat < 2^8 := b.toNat_lt
    have small : b.toNat < 2^64 := by omega
    have packed := congrArg (fun n => n % 2^64) (Nat.shiftLeft_add_eq_or_of_lt low w.toNat)
    simp only [Nat.or_mod_two_pow, Nat.mod_eq_of_lt small, Nat.shiftLeft_eq] at packed
    apply UInt64.toNat_inj.mp
    simpa [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_add, UInt64.toNat_mul,
      Nat.shiftLeft_eq, Nat.mod_add_mod] using packed.symm
  simpa only [readUint, readBody, show (8 : Nat).toUInt64 = 8 from rfl, step, readWord]
    using readWord_correct bs short

private def joinLines (n : Nat) (suffix : String) := [
  "static _Bool join_bits(Machine *m, Reader *r, unsigned int dst) {", "    RsSpan high, low;",
  "    uint8_t shift, width;",
  "    if (!rs_operand(m, r, &high) || !rs_operand(m, r, &low) || high.len > 8 || low.len > 8 || !rs_byte(r, &shift) || !rs_byte(r, &width) || shift > " ++ toString n ++ ")",
  "        return 0;", "    uint64_t a = read_uint(high), b = read_uint(low);",
  "    if (shift == " ++ toString n ++ ")", "        return a == 0 && write_uint(m, dst, b, width);",
  "    if (b >> shift || a > (18446744073709551615" ++ suffix ++ " >> shift))", "        return 0;",
  "    return write_uint(m, dst, (a << shift) | b, width);", "}"]

-- Clang spells UINT64_MAX with the suffix of the target's uint64_t.
private def joinBody : {n : Nat // (cHandlerLines! "values.c" "join_bits") = joinLines n "ULL" ∨
    (cHandlerLines! "values.c" "join_bits") = joinLines n "UL"} := ⟨64, by decide +kernel⟩

private def joinWord (a b : UInt64) (shift : UInt8) : Option UInt64 := do
  guard (shift.toNat ≤ joinBody.val)
  if shift.toNat = joinBody.val then
    guard (a = 0)
    return b
  guard (b >>> shift.toUInt64 = 0)
  guard (a ≤ ((18446744073709551615 : UInt64) >>> shift.toUInt64))
  return (a <<< shift.toUInt64) ||| b

private theorem fits {a b s : Nat} (range : s < 64) (low : b < 2^s) :
    a ≤ (2^64 - 1) / 2^s ↔ (a <<< s) + b < 2^64 := by
  have p : 0 < 2^s := Nat.two_pow_pos _
  have factor : 2^64 = 2^(64-s) * 2^s := by rw [← Nat.pow_add]; congr 1; omega
  have quot : (a * 2^s + b) / 2^s = a := by
    rw [Nat.mul_comm a _, Nat.mul_add_div p, Nat.div_eq_of_lt low, Nat.add_zero]
  rw [Nat.le_div_iff_mul_le p, Nat.shiftLeft_eq]
  have lt : a * 2^s ≤ 2^64 - 1 ↔ a * 2^s < 2^64 := by omega
  rw [lt, factor, Nat.mul_lt_mul_right p, ← Nat.div_lt_iff_lt_mul p, quot]

private theorem joinWord_eq (a b : UInt64) (shift : UInt8) :
    let v := (a.toNat <<< shift.toNat) + b.toNat
    joinWord a b shift = if shift.toNat ≤ 64 ∧ b.toNat < 2^shift.toNat ∧ v < 2^64
      then some v.toUInt64 else none := by
  intro v
  unfold joinWord
  dsimp only [joinBody]
  by_cases bound : shift.toNat ≤ 64
  · by_cases edge : shift.toNat = 64
    · have low := b.toNat_lt
      have z : a = 0 ↔ a.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
      simp only [v, edge, Nat.shiftLeft_eq, guard, Nat.le_refl, ↓reduceIte, bind, pure,
        Option.bind_some, low, true_and, z]
      by_cases az : a.toNat = 0
      · simp [az, low]
      · have big : ¬(a.toNat * 2^64 + b.toNat < 2^64) := by omega
        simp [az, big, failure]
    · have short : shift.toNat < 64 := by omega
      have count : shift.toUInt64.toNat % 64 = shift.toNat := by simp [Nat.mod_eq_of_lt short]
      have lo : b >>> shift.toUInt64 = 0 ↔ b.toNat < 2^shift.toNat := by
        rw [← UInt64.toNat_inj, UInt64.toNat_shiftRight, count, Nat.shiftRight_eq_div_pow]
        change _ / _ = 0 ↔ _
        simp [Nat.div_eq_zero_iff]
      have hi : a ≤ ((18446744073709551615 : UInt64) >>> shift.toUInt64) ↔
          a.toNat ≤ (2^64-1)/2^shift.toNat := by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_shiftRight, count, Nat.shiftRight_eq_div_pow]; rfl
      simp only [guard, bound, edge, ↓reduceIte, bind, pure, Option.bind_some, true_and, lo, hi]
      by_cases low : b.toNat < 2^shift.toNat
      · simp only [fits (a := a.toNat) short low]
        by_cases cap : v < 2^64
        · have below : a.toNat <<< shift.toNat < 2^64 := by dsimp [v] at cap; omega
          have word : (a <<< shift.toUInt64 ||| b).toNat = v := by
            simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, count, Nat.mod_eq_of_lt below,
              ← Nat.shiftLeft_add_eq_or_of_lt low, v]
          simpa [low, cap, v, failure] using congrArg some (UInt64.toNat_inj.mp
            (word.trans (UInt64.toNat_ofNat_of_lt' cap).symm))
        · simp [low, v, cap, failure] at *
      · simp [low, failure]
  · simp [guard, bound, failure]

def joinBits (f : Operand.Fetch σ) (e : Env σ) (s : State σ) (ord : Option UInt8)
    (dst : Nat) : Option (State σ) := do
  let (high, r) ← operand f e s ord s.code
  let (low, r) ← operand f e s ord r
  guard (high.length ≤ 8 ∧ low.length ≤ 8)
  let (shift, r) ← Reader.byte? e.program r
  let (width, r) ← Reader.byte? e.program r
  let word ← joinWord (readUint high) (readUint low) shift
  writeUint e s r dst word width

/-- Both source operands are borrowed from the same live store. The C
overflow checks, including its special shift of 64, preserve exactly the
values accepted by the VM's arbitrary-precision concatenation. -/
theorem joinBits_eq (f : Operand.Fetch σ) (e : Env σ) (s : State σ) (sized : Operand.Sized e.d)
    (ord : Option UInt8) (header hs ls shift width : UInt8) (family : header.toNat / 16 = 4)
    (tail : Bytes) {sizeMax budget : Nat} (good : Valid e s sizeMax budget)
    (wire : s.code.unread e.program = hs :: ls :: shift :: width :: tail) :
    Option.Rel (fun next vm => next.code.unread e.program = tail ∧ Valid e next sizeMax budget ∧
      view e next = vm) (joinBits f e s ord (header.toNat % 16))
      (base e.ctx (ord.map UInt8.toNat) header [hs,ls,shift,width] (view e s)) := by
  obtain ⟨_, live₁, rest₁⟩ := advance good.1 wire
  obtain ⟨_, live₂, rest₂⟩ := advance live₁ rest₁
  obtain ⟨readS, live₃, rest₃⟩ := advance live₂ rest₂
  obtain ⟨readW, live₄, rest₄⟩ := advance live₃ rest₃
  unfold joinBits
  rw [operand_eq f e s sized ord good good.1 wire]
  cases high : (view e s).source (ord.map UInt8.toNat) hs with
  | none => simp [base, family, high]
  | some a =>
    simp only [Option.map_some, bind, Option.bind_some]
    rw [operand_eq f e s sized ord good live₁ rest₁]
    cases low : (view e s).source (ord.map UInt8.toNat) ls with
    | none => simp [base, family, high, low]
    | some b =>
      simp only [Option.map_some, Option.bind_some]
      by_cases al : a.length ≤ 8 <;> by_cases bl : b.length ≤ 8
      all_goals try (solve | simp [base, family, high, low, al, bl, guard, failure])
      simp only [al, bl, and_self, guard, ↓reduceIte, pure, Option.bind_some, readS, readW]
      rw [joinWord_eq, readUint_eq _ al, readUint_eq _ bl]
      let n := (unsigned a <<< shift.toNat) + unsigned b
      by_cases sh : shift.toNat ≤ 64 <;> by_cases lo : unsigned b < 2^shift.toNat
      all_goals try (solve | simp [base, family, high, low, al, bl, sh, lo, guard, failure])
      by_cases bound : n < 2^64
      · have exactN : n.toUInt64.toNat = n := UInt64.toNat_ofNat_of_lt' bound
        have finish := writeUint_eq e s _ (header.toNat % 16) n.toUInt64 width good live₄ rest₄
        rw [exactN] at finish
        dsimp [n] at bound finish
        by_cases w₁ : 1 ≤ width.toNat <;> by_cases w₈ : width.toNat ≤ 8
        all_goals simpa [base, family, high, low, al, bl, sh, lo, w₁, w₈, bound, guard, failure]
          using finish
      · by_cases w₈ : width.toNat ≤ 8
        · have cap : 256^width.toNat ≤ 2^64 := Nat.pow_le_pow_right (by decide : 0 < 256) w₈
          have overflow : ¬ n < 256^width.toNat := by omega
          dsimp [n] at bound overflow
          by_cases w₁ : 1 ≤ width.toNat
          all_goals simp [base, family, high, low, al, bl, sh, lo, bound, w₁, w₈, overflow, guard, failure]
        · dsimp [n] at bound
          simp [base, family, high, low, sh, lo, bound, w₈, guard, failure]

end RegScript.CSource.BaseValue
