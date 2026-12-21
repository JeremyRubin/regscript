import RegScript.ZstdReplayWire

namespace RegScript.Zstd
open FourHNative (Memory)
open ZstdMatch (copyPieces pagePieces)

/-- Later fragments may reuse physical slots, but their logical writes
all begin at or beyond the current cursor. -/
theorem copyPieces_prefix (bytes : Memory) {pos dist : Nat}
    (positive : 0 < dist) (valid : dist ≤ pos) (parts : List Nat) :
    ∀ i < pos, copyPieces ZstdCopy.copy bytes pos dist parts i = bytes i := by
  induction parts generalizing bytes pos with
  | nil => exact fun _ _ => rfl
  | cons n ns ih =>
    intro i earlier
    rw [copyPieces, ih _ (by omega) i (by omega),
      ZstdCopy.copy_eq bytes pos dist n positive valid,
      FourHNative.copy_effect bytes pos dist n positive]
    change (if pos ≤ i ∧ i < pos+n then bytes (pos-dist + (i-pos)%dist) else bytes i) = _
    exact if_neg (by omega)

/-- Recover the logical output even for pages that the final physical
buffer no longer holds. -/
theorem wire_bytes {slot : Nat → Nat} {input output : Bytes} {dist len : Nat}
    (wire : wireCopy (some slot) input dist len = some output) :
    ∀ i < input.size+len, copyPieces ZstdCopy.copy (memory input) input.size dist
      (pagePieces input.size dist len) i = memory output i := by
  rw [← bulkCopy_eq] at wire
  by_cases ok : guarded (some slot) input dist len <;>
    cases live : checkPieces slot input.size dist (pagePieces input.size dist len) <;>
    simp [bulkCopy, guard, ok, live] at wire <;> try contradiction
  subst output
  intro i bound
  unfold memory
  rw [List.getElem?_toArray, (history_bytes _ _).2 i bound]
  rfl

/-- A page reported at the cursor agrees with the completed
output, including bytes written before the current match began. -/
theorem visit_prefix {written expected : Memory} {pos dist start count : Nat}
    {rest : List Nat} (positive : 0 < dist) (valid : dist ≤ pos)
    (same : ∀ i < pos, copyPieces ZstdCopy.copy written pos dist rest i = expected i)
    (span : start+count ≤ pos) :
    (List.range count).map (fun i => written (start+i)) =
      (List.range count).map (fun i => expected (start+i)) := by
  apply List.map_congr_left
  intro i mem
  have := List.mem_range.mp mem
  exact (copyPieces_prefix written positive valid rest (start+i) (by omega)).symm.trans
    (same _ (by omega))

/-- A successful paged match preserves every earlier logical byte. -/
theorem wire_prefix {slot : Nat → Nat} {input output : Bytes} {dist len : Nat}
    (wire : wireCopy (some slot) input dist len = some output) :
    ∀ i < input.size, memory input i = memory output i := by
  have ok : guarded (some slot) input dist len := by
    apply Decidable.byContradiction
    intro bad
    rw [wire_failed slot input dist len (.inl bad)] at wire
    contradiction
  intro i bound
  rw [← wire_bytes wire i (by omega), copyPieces_prefix _ ok.1 ok.2.1 _ i bound]

end RegScript.Zstd
