import RegScript.CSourceBaseValue
import RegScript.CValueOps

namespace RegScript.CSource.BaseValue
open VM MixedExec

private def fieldLines (n : Nat) := [
  "static uint8_t field(RsSpan data, size_t bit, unsigned int width) {",
  "    unsigned int avail = " ++ toString n ++ " - bit % 8;",
  "    unsigned int value = data.data[bit / 8];", "    if (width <= avail)",
  "        value >>= avail - width;", "    else {", "        unsigned int extra = width - avail;",
  "        value = (value << extra) | (data.data[bit / 8 + 1] >> (8 - extra));", "    }",
  "    return (uint8_t)(value & ((1U << width) - 1));", "}"]

private def fieldBody : {n : Nat // (cHandlerLines! "values.c" "field") = fieldLines n} :=
  ⟨8, by decide +kernel⟩

private def fieldWord (a : UInt8) (next : Unit → UInt8) (off width : UInt8) : UInt8 :=
  let avail := fieldBody.val.toUInt32 - off.toUInt32
  let w := width.toUInt32
  let value := if w ≤ avail then a.toUInt32 >>> (avail - w) else
    let extra := w - avail
    (a.toUInt32 <<< extra) ||| ((next ()).toUInt32 >>> (8 - extra))
  (value &&& ((1 <<< w) - 1)).toUInt8

private theorem fieldWord_eq (a b off w : UInt8) (off8 : off < 8) (w1 : 0 < w) (w8 : w ≤ 8) :
    fieldWord a (fun _ => b) off w = (windowField a b (16 - (off + w)) w).toUInt8 := by
  have offL : off.toNat < 8 := off8
  have wL : 0 < w.toNat := w1
  have wH : w.toNat ≤ 8 := w8
  have os : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 ∨ off = 4 ∨ off = 5 ∨ off = 6 ∨ off = 7 := by simp only [← UInt8.toNat_inj, UInt8.reduceToNat]; omega
  have ws : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 := by simp only [← UInt8.toNat_inj, UInt8.reduceToNat]; omega
  have smallA : a.toNat < 256 := a.toNat_lt
  have smallB : b.toNat < 256 := b.toNat_lt
  have join (n m : Nat) (split : n + m = 8) :
      ((a.toNat <<< n) % 4294967296 ||| (b.toNat >>> m)) = (a.toNat <<< n) + (b.toNat >>> m) := by
    have bound : 2^n ≤ 2^8 := Nat.pow_le_pow_right (by decide) (by omega)
    have exactA : a.toNat <<< n < 4294967296 := by
      have le := Nat.mul_le_mul (Nat.le_of_lt smallA) bound
      rw [Nat.shiftLeft_eq]; omega
    have low : b.toNat >>> m < 2^n := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, split]
      exact smallB
    rw [Nat.mod_eq_of_lt exactA, ← Nat.shiftLeft_add_eq_or_of_lt low]
  have shift : ((16 : UInt8) - (off+w)).toNat = 16-(off.toNat+w.toNat) := by
    have le : off+w ≤ 16 := by simp [UInt8.le_iff_toNat_le, UInt8.toNat_add]; omega
    simp [UInt8.toNat_sub_of_le _ _ le, UInt8.toNat_add, Nat.mod_eq_of_lt (show off.toNat + w.toNat < 256 by omega)]
  have geom := windowField_toNat a b (16 - (off+w)) w (by omega) wH
  rw [shift] at geom
  have cap : 2^w.toNat ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < 2) wH
  have truncate (v : UInt32) :
      ((v &&& ((1 <<< w.toUInt32)-1)).toUInt8).toNat = v.toNat % 2^w.toNat := by
    have power : ((1 : UInt32) <<< w.toUInt32).toNat = 2^w.toNat := by
      simp [UInt32.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : w.toNat < 32),
        Nat.mod_eq_of_lt (by omega : 2^w.toNat < 2^32)]
    have one : (1 : UInt32) ≤ (1 <<< w.toUInt32) :=
      UInt32.le_iff_toNat_le.mpr (power ▸ Nat.two_pow_pos _)
    rw [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_sub_of_le _ _ one, power]
    change (v.toNat &&& (2^w.toNat - 1)) % 256 = _
    rw [Nat.and_two_pow_sub_one_eq_mod]; apply Nat.mod_eq_of_lt
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) cap
  apply UInt8.toNat_inj.mp
  unfold fieldWord
  rw [show fieldBody.val.toUInt32 = 8 from rfl]
  simp only [truncate, UInt16.toNat_toUInt8, geom]
  rcases os with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases ws with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [UInt32.toNat_shiftRight,
      UInt32.toNat_shiftLeft, UInt32.toNat_or, UInt8.toNat_toUInt32]
  all_goals try simp (disch := decide) only [join]
  all_goals simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] <;> omega

/-- Select bytes by address. Only the spanning branch of the C helper
evaluates the load of the following byte. -/
def fieldAt (data : Bytes) (bit : Nat) (w : UInt8) : UInt8 :=
  match data.drop (bit / 8) with
  | [] => 0
  | a :: tail => fieldWord a (fun _ => tail.headD 0) (bit % 8).toUInt8 w

theorem fieldAt_eq (data : Bytes) (bit : Nat) (w : UInt8) (w1 : 0 < w.toNat) (w8 : w.toNat ≤ 8)
    (fits : bit + w.toNat ≤ 8 * data.length) :
    fieldAt data bit w = UInt8.ofNat (field (unsigned data) (8*data.length) bit w.toNat) := by
  let i := bit / 8
  let pre := data.take i
  let off := (bit % 8).toUInt8
  have iSmall : i < data.length := by dsimp [i]; omega
  have len : pre.length = i := by simp [pre, Nat.min_eq_left (Nat.le_of_lt iSmall)]
  have offset : off.toNat = bit % 8 := Nat.mod_eq_of_lt (by omega)
  have align : 8*pre.length + off.toNat = bit := by rw [len, offset]; dsimp [i]; omega
  have low : off.toNat < 8 := by rw [offset]; omega
  have shift : (16 : UInt8) - (off + w) = UInt8.ofNat (16 - (off.toNat + w.toNat)) := by
    apply UInt8.toNat_inj.mp
    have le : off + w ≤ 16 := by
      simp only [UInt8.le_iff_toNat_le, UInt8.toNat_add, UInt8.reduceToNat]; omega
    rw [UInt8.toNat_sub_of_le _ _ le]
    simp only [UInt8.toNat_add, UInt8.toNat_ofNat']
    change 16 - ((off.toNat + w.toNat) % 256) = (16 - (off.toNat + w.toNat)) % 256
    omega
  have word (a b : UInt8) := fieldWord_eq a b off w
    (show off < 8 from low) (show 0 < w from w1) (show w ≤ 8 from w8)
  have splitData : pre ++ data.drop i = data := List.take_append_drop ..
  unfold fieldAt
  change (match data.drop i with | [] => _ | a :: tail => fieldWord a _ off w) = _
  cases suffix : data.drop i with
  | nil =>
    have := List.length_drop (i := i) (l := data)
    rw [suffix] at this; simp at this; omega
  | cons a more =>
    cases more with
    | nil =>
      rw [suffix] at splitData
      have span : off.toNat + w.toNat ≤ 8 := by
        have size := congrArg List.length splitData
        simp at size; omega
      have geom := field_final_byte pre a off w low w1 span
      rw [align, splitData] at geom
      simp [word, shift, geom]
    | cons b rest =>
      rw [suffix] at splitData
      have dataEq : pre ++ [a,b] ++ rest = data := by simpa [List.append_assoc] using splitData
      have geom := field_two_bytes pre rest a b off w low w1 w8
      rw [align, dataEq] at geom
      simp [word, shift, geom]

private def digitsLines (limit : Nat) := [
  "static _Bool digits(Machine *m, Reader *r, unsigned int dst) {", "    RsSpan value;",
  "    uint8_t offset, width, count, result[" ++ toString limit ++ "];",
  "    if (!rs_operand(m, r, &value) || !rs_byte(r, &offset) || !rs_byte(r, &width) || !rs_byte(r, &count) || width < 1 || width > 8 || count < 1 || count > " ++ toString limit ++ " || offset + (size_t)width * count > 8 * value.len || !debit(m, count))",
  "        return 0;", "    for (unsigned int i = 0; i < count; ++i)",
  "        result[i] = field(value, offset + i * width, width);",
  "    return rs_write_value(m, dst, (RsSpan){result, count});", "}"]

private def digitsBody : {n : Nat // (cHandlerLines! "values.c" "digits") = digitsLines n} :=
  ⟨64, by decide +kernel⟩

def digits (f : Operand.Fetch σ) (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) :
    Option (State σ) := do
  let (v, r) ← operand f e s ord s.code
  let (off, r) ← Reader.byte? e.program r
  let (width, r) ← Reader.byte? e.program r
  let (count, r) ← Reader.byte? e.program r
  guard (1 ≤ width.toNat ∧ width.toNat ≤ 8 ∧ 1 ≤ count.toNat ∧ count.toNat ≤ digitsBody.val ∧
    off.toNat + width.toNat * count.toNat ≤ 8 * v.length)
  let paid ← pay s count.toNat
  put e paid r dst ((List.range count.toNat).map fun i => fieldAt v (off.toNat + i*width.toNat) width)

theorem digits_eq (f : Operand.Fetch σ) (e : Env σ) (s : State σ) (sized : Operand.Sized e.d)
    (ord : Option UInt8) (header sel off width count : UInt8) (family : header.toNat / 16 = 9)
    (tail : Bytes) {sizeMax budget : Nat} (good : Valid e s sizeMax budget) (small : budget < 2^32)
    (wire : s.code.unread e.program = sel :: off :: width :: count :: tail) :
    Option.Rel (fun next vm => next.code.unread e.program = tail ∧ Valid e next sizeMax budget ∧
      view e next = vm) (digits f e s ord (header.toNat % 16))
      (base e.ctx (ord.map UInt8.toNat) header [sel,off,width,count] (view e s)) := by
  obtain ⟨_, live₁, rest₁⟩ := advance good.1 wire
  obtain ⟨ro, live₂, rest₂⟩ := advance live₁ rest₁
  obtain ⟨rw', live₃, rest₃⟩ := advance live₂ rest₂
  obtain ⟨rc, live₄, rest₄⟩ := advance live₃ rest₃
  unfold digits
  rw [operand_eq f e s sized ord good good.1 wire]
  cases lookup : (view e s).source (ord.map UInt8.toNat) sel with
  | none => simp [base, family, lookup]
  | some v =>
    simp only [Option.map_some, bind, Option.bind_some, ro, rw', rc, digitsBody]
    simp only [base, family, lookup, bind, Option.bind_some, Bool.and_eq_true,
      decide_eq_true_eq, and_assoc]
    by_cases geometry : 1 ≤ width.toNat ∧ width.toNat ≤ 8 ∧ 1 ≤ count.toNat ∧ count.toNat ≤ 64 ∧
        off.toNat + width.toNat * count.toNat ≤ 8 * v.length
    · simp only [guard, geometry, pure]
      have payLaw := pay_eq e s count.toNat good small
      cases paid : pay s count.toNat <;> rw [paid] at payLaw
      all_goals
        cases vm : (view e s).debit count.toNat <;> rw [vm] at payLaw
        all_goals cases payLaw
      case none.none.none => exact .none
      case some.some.some n m rel =>
        obtain ⟨_, fresh, rfl⟩ := rel
        have bytes := List.map_congr_left (l := List.range count.toNat) (fun i mem =>
          fieldAt_eq v (off.toNat + i * width.toNat) width geometry.1 geometry.2.1 (by
            have idx : i + 1 ≤ count.toNat := List.mem_range.mp mem
            have len := Nat.mul_le_mul_left width.toNat idx
            rw [Nat.mul_succ, Nat.mul_comm width.toNat i] at len
            exact Nat.le_trans (by omega) geometry.2.2.2.2))
        rw [bytes]
        exact put_eq e n _ _ _ fresh live₄ rest₄
    · simp [guard, geometry, failure]

end RegScript.CSource.BaseValue
