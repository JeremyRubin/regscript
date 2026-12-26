import RegScript.ZstdBlock
import RegScript.ZstdReplayWire

/-! Byte indices of direct output. The wire model constructs a list
    backwards, but the resident decoder writes the bytes forwards. -/
namespace RegScript.Zstd.Sequence

open FourHNative (history)

theorem resident_copy (out : Bytes) (d n : Nat) (pos : 0 < d) (back : d ≤ out.size) :
    ∃ result, wireCopy none out d n = some result ∧ result.size = out.size+n ∧
      ∀ i, i < out.size+n →
        result[i]? = out[if i < out.size then i else out.size-d+(i-out.size)%d]? := by
  let final := ZstdCopy.copy (memory out) out.size d n
  let result := (history final (out.size+n)).reverse.toArray
  have ok : guarded none out d n := ⟨pos,back,by simp⟩
  obtain ⟨size,bytes⟩ := history_bytes final (out.size+n)
  refine ⟨result,?_,by unfold result; rw [List.size_toArray,size],?_⟩
  · rw [← bulkCopy_eq]
    simp [bulkCopy,guard,ok,result,final]
  intro i hi
  unfold result
  rw [List.getElem?_toArray,bytes i hi]
  unfold final
  rw [ZstdCopy.copy_eq _ _ _ _ pos back,FourHNative.copy_effect _ _ _ _ pos]
  change some (if out.size ≤ i ∧ i < out.size+n then
    memory out (out.size-d+(i-out.size)%d) else memory out i) = _
  by_cases early : i < out.size
  · rw [if_neg (by omega),if_pos early,memory,Array.getElem?_eq_getElem early]
    rfl
  have idx : out.size-d+(i-out.size)%d < out.size := by
    have := Nat.mod_lt (i-out.size) pos
    omega
  rw [if_pos (by omega),if_neg early,memory,Array.getElem?_eq_getElem idx]
  rfl

theorem render_one (lit : Bytes) (s : ZstdBounds.Sequence)
    (count : s.literals ≤ lit.size) (pos : 0 < s.distance) (back : s.distance ≤ s.literals) :
    ∃ out, render wireCopy none lit #[] 0 [s] = some out ∧ out.size = lit.size+s.length ∧
      (∀ i, i < s.literals+s.length → out[i]? =
        lit[if i < s.literals then i else s.literals-s.distance+(i-s.literals)%s.distance]?) ∧
      ∀ i, i < lit.size-s.literals → out[s.literals+s.length + i]? = lit[s.literals + i]? := by
  let first := lit.extract 0 s.literals
  have size : first.size = s.literals := by simp [first,Array.size_extract,Nat.min_eq_left count]
  obtain ⟨copied,run,width,bytes⟩ := resident_copy first s.distance s.length pos (by omega)
  rw [size] at width bytes
  refine ⟨copied ++ lit.extract s.literals lit.size,?_,?_,?_,?_⟩
  · simp [render,show lit.extract 0 s.literals = first from rfl,run]
  · rw [Array.size_append,width,Array.size_extract]
    omega
  · intro i hi
    have := Nat.mod_lt (i-s.literals) pos
    rw [Array.getElem?_append_left (by omega),bytes i hi]
    unfold first
    rw [Array.getElem?_extract]
    simp only [Nat.zero_add]
    split <;> split <;> first | rfl | omega
  intro i hi
  rw [Array.getElem?_append_right (by omega),width,Nat.add_sub_cancel_left,Array.getElem?_extract]
  split <;> first | rfl | omega

end RegScript.Zstd.Sequence
