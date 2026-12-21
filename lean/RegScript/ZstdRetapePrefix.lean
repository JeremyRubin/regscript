import RegScript.Zstd

/-! A change of schedule preserves the compact length, payload and
serialized byte count. Match checks still have to pass on the new tape. -/
namespace RegScript.Zstd

open WordEncoding (Byte Word unpackCompact readLE load32)

/-- Replace only the packed choices following a scheduled size prefix.
The body excludes the compression selector. -/
def retape (body : List Byte) (tape : ByteArray) : List Byte :=
  body.take 5 ++ (tape.data.toList.map UInt8.toBitVec ++ body.drop (5 + tape.size))

private theorem compact_width {body : List Byte} {n : Nat} {word : Word}
    (parse : unpackCompact (body.take n) = some word)
    (large : 131072 < word.toNat) (cap : n ≤ 5) : n = 5 := by
  have short : (body.take n).length ≤ n := by simp; omega
  generalize body.take n = bytes at parse short
  match bytes with
  | [] | [_,_] | [_,_,_,_] => contradiction
  | [a] =>
    simp [unpackCompact] at parse
    obtain ⟨_,rfl⟩ := parse
    rw [BitVec.toNat_setWidth] at large
    have := a.isLt
    omega
  | [tag,a,b] =>
    by_cases mark : tag = 253
    · subst tag
      simp [unpackCompact] at parse
      obtain ⟨_,rfl⟩ := parse
      rw [show readLE [a,b] = readLE [a,b,0,0] by rfl, load32] at large
      simp only [BitVec.toNat_append, BitVec.toNat_setWidth] at large
      simp at large
      rw [← Nat.shiftLeft_add_eq_or_of_lt a.isLt, Nat.shiftLeft_eq] at large
      have := a.isLt
      have := b.isLt
      omega
    · simp [unpackCompact] at parse
      split at parse <;> grind
  | _::_::_::_::_::_ => simp at short; omega

theorem admit_retape {body physical h} (ok : admit body physical = some h)
    (large : 131072 < h.size) (tape : ByteArray)
    (len : tape.size = (choiceBits h.size + 7) / 8)
    (pad : choiceBits h.size % 8 ≠ 0 →
      ∃ last, (tape.data.toList.map UInt8.toBitVec).getLast? = some last ∧
        last.toNat < 2 ^ (choiceBits h.size % 8)) :
    (retape body tape).length = body.length ∧
      admit (retape body tape) physical = some {h with tape := tape.data.toList.map UInt8.toBitVec} := by
  simp [admit, guard, Option.bind_eq_some_iff] at ok
  obtain ⟨tag,head,word,parse,limits,wit,room,res⟩ := ok
  let width := if tag < 253 then 1 else if tag = 253 then 3 else 5
  have fields : h.size = word.toNat ∧
      h.payload = body.drop (width + (choiceBits word.toNat + 7) / 8) := by
    split at res
    · cases res
      exact ⟨rfl,rfl⟩
    · simp [Option.bind_eq_some_iff] at res
      obtain ⟨_,_,_,rfl⟩ := res
      exact ⟨rfl,rfl⟩
  obtain ⟨size,payload⟩ := fields
  have wide := compact_width parse (by omega) (show width ≤ 5 by unfold width; split <;> (try split) <;> omega)
  rw [wide] at parse room
  rw [size] at len pad
  have five : (body.take 5).length = 5 := by simp; omega
  have mapLen : (tape.data.toList.map UInt8.toBitVec).length = tape.size := by
    simp only [List.length_map, Array.length_toList, ByteArray.size]
  have count : (retape body tape).length = body.length := by
    simp only [retape, List.length_append, mapLen, five, List.length_drop]
    omega
  have take : (retape body tape).take 5 = body.take 5 := by
    rw [retape, List.take_append_of_le_length (by omega)]
    exact List.take_of_length_le (by omega)
  have drop : (retape body tape).drop 5 =
      tape.data.toList.map UInt8.toBitVec ++ body.drop (5 + tape.size) := by
    rw [retape, List.drop_append, five]
    simp
  refine ⟨count, ?_⟩
  simp [admit, guard, Option.bind_eq_some_iff, count]
  refine ⟨tag, by simp only [retape, List.head?_append, List.head?_take, head]; rfl, word, ?_, limits, wit, ?_, ?_⟩
  · rw [wide, take]
    exact parse
  · rw [wide]
    exact room
  · rw [wide, ← len, ← List.drop_drop, drop, ← mapLen, List.take_left, List.drop_left]
    change width = 5 at wide
    rw [wide, ← len] at payload
    rw [size, payload, mapLen]
    split
    · rfl
    · rename_i partialByte
      obtain ⟨last,found,valid⟩ := pad partialByte
      simp [found, valid]

end RegScript.Zstd
