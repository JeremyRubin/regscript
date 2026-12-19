import RegScript.ZstdPages
import RegScript.Zstd

/-! Serialize the greedy page assignments as low-bit-first six-bit fields.
Four consecutive choices occupy three bytes. The final group omits the
unused bytes and leaves the high padding bits zero. -/
namespace RegScript.Zstd

private def packBytes : List Nat → List UInt8
  | [] => []
  | [a] => [a.toUInt8]
  | [a,b] => [(a + 64*b).toUInt8, (b/4).toUInt8]
  | [a,b,c] => [(a + 64*b).toUInt8, (b/4 + 16*c).toUInt8, (c/16).toUInt8]
  | a::b::c::d::tail =>
    (a + 64*b).toUInt8 :: (b/4 + 16*c).toUInt8 :: (c/16 + 4*d).toUInt8 :: packBytes tail

def packChoices (choices : List Nat) : ByteArray := ⟨(packBytes choices).toArray⟩

theorem packChoices_size (choices : List Nat) :
    (packChoices choices).size = (6 * choices.length + 7) / 8 := by
  change (packBytes choices).length = _
  induction choices using packBytes.induct <;>
    simp [packBytes] at * <;> omega

private theorem byteAt_list (bytes : List UInt8) (i : Nat) :
    byteAt ⟨bytes.toArray⟩ i = (bytes[i]?.getD 0).toNat := by
  rw [← List.getElem?_toArray]
  rfl

private theorem skip_group (a b c : UInt8) (tail : List UInt8) (i : Nat) :
    wordRead ⟨(a::b::c::tail).toArray⟩ ((i+4)*6) 6 =
      wordRead ⟨tail.toArray⟩ (i*6) 6 := by
  have skip (off n : Nat) :
      little ⟨(a::b::c::tail).toArray⟩ (off+3) n =
        little ⟨tail.toArray⟩ off n := by
    induction n generalizing off with
    | zero => rfl
    | succ n ih =>
      rw [little, little, show off + 3 + 1 = off + 1 + 3 by omega, ih]
      simp [byteAt_list]
  rw [wordRead, wordRead, show (i+4)*6 / 8 = i*6 / 8 + 3 by omega,
    show (i+4)*6 % 8 = i*6 % 8 by omega, skip]

private theorem head_group {a b c d : Nat} (tail : List UInt8)
    (ha : a < 64) (hb : b < 64) (hc : c < 64) (hd : d < 64) :
    let data := ByteArray.mk (((a + 64*b).toUInt8 :: (b/4 + 16*c).toUInt8 ::
      (c/16 + 4*d).toUInt8 :: tail).toArray)
    wordRead data 0 6 = a ∧ wordRead data 6 6 = b ∧
      wordRead data 12 6 = c ∧ wordRead data 18 6 = d := by
  simp [wordRead, little, byteAt_list, Nat.shiftRight_eq_div_pow, -UInt8.ofNat_add, -UInt8.ofNat_mul]
  omega

private theorem choice_field {choices : List Nat} (range : ∀ s ∈ choices, s < 64)
    {i : Nat} (hi : i < choices.length) :
    wordRead (packChoices choices) (i*6) 6 = choices[i] := by
  induction choices using packBytes.induct generalizing i with
  | case1 => simp at hi
  | case2 a =>
    have head := head_group [] (range a (by simp)) (b := 0) (c := 0) (d := 0)
      (by decide) (by decide) (by decide)
    have : i = 0 := by simp at hi; omega
    subst i
    exact head.1
  | case3 a b =>
    have head := head_group [] (range a (by simp)) (range b (by simp)) (c := 0) (d := 0)
      (by decide) (by decide)
    match i with
    | 0 => exact head.1
    | 1 => exact head.2.1
    | i+2 => simp at hi; omega
  | case4 a b c =>
    have head := head_group [] (range a (by simp)) (range b (by simp)) (range c (by simp))
      (d := 0) (by decide)
    match i with
    | 0 => exact head.1
    | 1 => exact head.2.1
    | 2 => exact head.2.2.1
    | i+3 => simp at hi; omega
  | case5 a b c d tail ih =>
    have head := head_group (packBytes tail) (range a (by simp)) (range b (by simp))
      (range c (by simp)) (range d (by simp))
    match i with
    | 0 => exact head.1
    | 1 => exact head.2.1
    | 2 => exact head.2.2.1
    | 3 => exact head.2.2.2
    | i+4 =>
      unfold packChoices
      rw [packBytes, skip_group]
      exact ih (fun s h => range s (by simp [h])) (by simpa using hi)

private theorem mem_range {choices : List Nat}
    (range : ∀ i (h : i < choices.length), choices[i] < 2^6) :
    ∀ s ∈ choices, s < 64 := by
  intro s mem
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  exact range i hi

theorem unpack_packChoices {choices : List Nat} {count : Nat}
    (len : choices.length = count - 64)
    (range : ∀ i (h : i < choices.length), choices[i] < 2^6) :
    unpackChoices wordRead (packChoices choices) count = choices := by
  apply List.ext_getElem (by simp [unpackChoices, len])
  intro i _ hi
  simpa [unpackChoices] using choice_field (mem_range range) hi

private theorem last_bound {choices : List Nat} (range : ∀ s ∈ choices, s < 64)
    (partialByte : 6 * choices.length % 8 ≠ 0) :
    ∃ last, (packBytes choices).getLast? = some last ∧
      last.toNat < 2 ^ (6 * choices.length % 8) := by
  induction choices using packBytes.induct with
  | case1 => simp at partialByte
  | case2 a => simp [packBytes] at *; omega
  | case3 a b => simp [packBytes] at *; omega
  | case4 a b c => simp [packBytes] at *; omega
  | case5 a b c d tail ih =>
    have eq : 6 * (a::b::c::d::tail).length % 8 = 6 * tail.length % 8 := by
      simp only [List.length_cons]
      omega
    rw [eq] at partialByte ⊢
    obtain ⟨last, endByte, bound⟩ := ih (fun s h => range s (by simp [h])) partialByte
    have ne : packBytes tail ≠ [] := by intro h; simp [h] at endByte
    exact ⟨last, by simp [packBytes, List.getLast?_cons_of_ne_nil ne, endByte], bound⟩

theorem packChoices_padding {choices : List Nat}
    (range : ∀ i (h : i < choices.length), choices[i] < 2^6)
    (partialByte : 6 * choices.length % 8 ≠ 0) :
    ∃ last, ((packChoices choices).data.toList.map UInt8.toBitVec).getLast? = some last ∧
      last.toNat < 2 ^ (6 * choices.length % 8) := by
  obtain ⟨last, endByte, bound⟩ := last_bound (mem_range range) partialByte
  exact ⟨last.toBitVec, by simp [packChoices, endByte], bound⟩

/-- The capacity test supplies actual wire bytes whose readings satisfy
every match and execution last-use requirement. -/
theorem packed_six_bit_tape {count last} (fits : PageSchedule.Fits 64 count last) :
    ∃ choices, PageSchedule.greedy 64 last count = some choices ∧
      unpackChoices wordRead (packChoices choices) count = choices ∧
      PageSchedule.Valid 64 count last (unpackChoices wordRead (packChoices choices) count) ∧
      (packChoices choices).size = (6 * (count-64) + 7) / 8 ∧
      (6 * (count-64) % 8 ≠ 0 →
        ∃ byte, ((packChoices choices).data.toList.map UInt8.toBitVec).getLast? = some byte ∧
          byte.toNat < 2 ^ (6 * (count-64) % 8)) := by
  obtain ⟨choices, greedy, valid, len, range⟩ := PageSchedule.six_bit_tape fits
  have unpack := unpack_packChoices len range
  refine ⟨choices, greedy, unpack, by rwa [unpack], ?_, ?_⟩
  · rw [packChoices_size, len]
  · rw [← len]
    exact packChoices_padding range

-- A full group and a final partial byte. The first three bytes
-- encode the replacement sequence used in ExecutionExamples.
#guard (packChoices [1,2,3,4,63]).data == #[0x81,0x30,0x10,0x3f]

end RegScript.Zstd
