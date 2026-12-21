import RegScript.RV.Copy.Group

namespace RegScript.RVCopyLiterals
open RV64 Zstd

/-- Compose adjacent groups in the same destination. The second
group must preserve the first group's output bytes. -/
theorem Appended.join {old middle output : ByteArray} {m m' : RAM} {dst n k : Nat}
    (a : Appended old middle m dst n)
    (b : Appended middle output m' (dst+n) k)
    (kept : ∀ i < n, m' (dst+i) = m (dst+i)) :
    Appended old output m' dst (n+k) := by
  have len := a.size
  have size := b.size
  refine ⟨by omega, ?_, ?_⟩
  · have first := congrArg (fun bs : ByteArray => bs.extract 0 old.size) b.prior
    rw [ByteArray.extract_extract, Nat.zero_add, Nat.zero_add,
      Nat.min_eq_left (by omega), a.prior] at first
    exact first
  intro i hi
  by_cases earlier : i < n
  · have same := congrArg (fun bs : ByteArray => bs[old.size+i]?) b.prior
    change (output.extract 0 middle.size)[old.size+i]? = _ at same
    rw [getElem?_pos _ _ (by rw [ByteArray.size_extract]; omega), ByteArray.getElem_extract] at same
    simp only [Nat.zero_add] at same
    rw [getElem?_pos _ _ (by omega), same, kept i earlier, a.bytes i earlier]
  · have found := b.bytes (i-n) (by omega)
    rw [show middle.size+(i-n) = old.size+i by omega,
      show dst+n+(i-n) = dst+i by omega] at found
    exact found

theorem grouped_append {tree : Huffman} (filled : Filled tree) (input old : ByteArray)
    (left a b : Nat) :
    grouped (prepareTable tree.runs) tree.log input left old (a+b) =
      (grouped (prepareTable tree.runs) tree.log input left old a).bind fun mid =>
        grouped (prepareTable tree.runs) tree.log input mid.1 mid.2 b := by
  simp only [grouped_eq _ _ _ _ _ _ filled.1, scalar_append]
  rfl

end RegScript.RVCopyLiterals
