import RegScript.ZstdReplayCopy

namespace RegScript.Zstd
open FourHNative (Memory history)
open ZstdMatch (copyPieces pagePieces)

private theorem history_bytes (m : Memory) (n : Nat) :
    (history m n).reverse.length = n ∧
      ∀ i < n, (history m n).reverse[i]? = some (m i) := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    rw [history, List.reverse_cons, List.length_append, ih.1]
    refine ⟨rfl, ?_⟩
    intro i hi
    by_cases last : i = n
    · rw [last, List.getElem?_append_right (by omega), ih.1, Nat.sub_self]
      rfl
    · rw [List.getElem?_append_left (by rw [ih.1]; omega), ih.2 i (by omega)]

/-- The physical effect of a successful sequence of match fragments
agrees at every address with replaying the wire decoder's output. -/
theorem wire_replay (slot : Nat → Nat) (initial : Memory) (input : Bytes) {dist len : Nat}
    (ok : guarded (some slot) input dist len)
    (live : checkPieces slot input.size dist (pagePieces input.size dist len)) :
    let result := copyPieces ZstdCopy.copy (memory input) input.size dist
      (pagePieces input.size dist len)
    ∃ output, wireCopy (some slot) input dist len = some output ∧
      output.size = input.size+len ∧
      (∀ i, Physical.replay slot initial result (input.size+len) i =
        Physical.replay slot initial (memory output) output.size i) := by
  intro result
  let output := (history result (input.size+len)).reverse.toArray
  obtain ⟨length, same⟩ := history_bytes result (input.size+len)
  have size : output.size = input.size+len := by
    unfold output
    rw [List.size_toArray, length]
  refine ⟨output, ?_, size, ?_⟩
  · rw [← bulkCopy_eq]
    simp [bulkCopy, guard, ok, live, output, result]
  · rw [size]
    apply Physical.replay_congr
    intro j before
    unfold memory output
    rw [List.getElem?_toArray, same j before]
    rfl

theorem wire_failed (slot : Nat → Nat) (input : Bytes) (dist len : Nat)
    (failed : ¬guarded (some slot) input dist len ∨
      ¬checkPieces slot input.size dist (pagePieces input.size dist len)) :
    wireCopy (some slot) input dist len = none := by
  rw [← arrayCopy_eq]
  by_cases ok : guarded (some slot) input dist len
  · simp [arrayCopy, guard, ok, failed.resolve_left (fun bad => bad ok)]
  · simp [arrayCopy, guard, ok]

theorem wire_empty (slot : Nat → Nat) (input : Bytes) (dist : Nat)
    (ok : guarded (some slot) input dist 0) :
    wireCopy (some slot) input dist 0 = some input := by
  rw [← arrayCopy_eq]
  simp [arrayCopy, guard, ok, pagePieces, checkPieces, copyArray]

end RegScript.Zstd
