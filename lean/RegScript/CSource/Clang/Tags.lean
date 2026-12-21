namespace RegScript.CSource.Clang

/-- The kernel's UTF-8 decoder builds a growing array. Clang tags
usually need just one character per byte. -/
def tagChars (s : String) : List Char :=
  let bytes := s.toByteArray.data.toList
  if bytes.all (· < 128) then bytes.map Char.ofUInt8 else s.toList

theorem tagChars_eq (s : String) : tagChars s = s.toList := by
  have ascii (bs : List UInt8) (small : bs.all (· < 128)) :
      (bs.map Char.ofUInt8).flatMap String.utf8EncodeChar = bs := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at small
      have bound : b.toNat ≤ 127 := Nat.le_of_lt_succ small.1
      simp [String.utf8EncodeChar,Char.ofUInt8,bound,ih small.2]
  simp only [tagChars]
  split
  · rename_i h
    apply String.ofList_injective
    rw [String.ofList_toList,← String.toByteArray_inj]
    apply ByteArray.ext
    simp [String.ofList,List.utf8Encode,ascii _ h]
  · rfl

end RegScript.CSource.Clang
