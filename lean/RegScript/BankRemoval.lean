import RegScript.BankStorage

/-! TAKE snapshots the removed value, shifts full slots in increasing logical
order and shortens the live range. Slots may wrap in physical memory. -/
namespace RegScript.BankStorage
open Deque (index)

/-- Increasing slot addresses in the loop are logical positions; each pair
of physical addresses is computed separately modulo capacity. -/
def shiftSuffix (first cap pos : Nat) (slots : Nat → Slot) : Nat → Nat → Slot
  | 0 => slots
  | n+1 =>
    let dest := index first pos cap
    let src := index first (pos+1) cap
    shiftSuffix first cap (pos+1) (Deque.write slots dest (slots src)) n

theorem shifted_lookup (first cap pos n : Nat) (slots : Nat → Slot)
    (bounded : pos+n < cap) (j : Nat) (live : j < cap) :
    shiftSuffix first cap pos slots n (index first j cap) =
      slots (index first (if pos ≤ j ∧ j < pos+n then j+1 else j) cap) := by
  induction n generalizing pos slots with
  | zero => simp [shiftSuffix, show ¬(pos ≤ j ∧ j < pos) by omega]
  | succ n ih =>
    rw [shiftSuffix, ih (pos+1) _ (by omega)]
    by_cases same : j = pos
    · subst j
      simp [Deque.write, show ¬pos+1 ≤ pos by omega]
    · by_cases inside : pos+1 ≤ j ∧ j < pos+1+n
      · have neq := Ne.symm (Deque.index_ne (first := first) (show pos < j+1 by omega)
          (show j+1 < cap by omega))
        simp [inside, Deque.write, neq, show pos ≤ j ∧ j < pos+(n+1) by omega]
      · have diff : index first j cap ≠ index first pos cap := by
          rcases Nat.lt_or_gt_of_ne same with lt | gt
          · exact Deque.index_ne lt (by omega)
          · exact Ne.symm (Deque.index_ne gt live)
        simp [inside, Deque.write, diff, show ¬(pos ≤ j ∧ j < pos+(n+1)) by omega]

def Ring.take (r : Ring) (s : Shape) (age : Nat) : Option (Bytes × Ring) := do
  guard (age < r.count)
  let pos := r.count-1-age
  let slots := shiftSuffix r.first s.capacity pos r.slots age
  return (r.atForward s pos, { r with count := r.count-1, slots })

theorem take_eq (r : Ring) (s : Shape) (age : Nat) (valid : r.valid s) :
    (r.take s age).map (fun (v,next) => (v, next.view s)) =
      (peek (r.view s) age).map (fun v => (v, (r.view s).eraseIdx (r.count-1-age))) := by
  rw [← peek_eq]
  by_cases live : age < r.count
  · let pos := r.count-1-age
    have bound : pos+age < s.capacity := by dsimp [pos]; have := valid.2.1; omega
    simp [Ring.take, Ring.peek, live, guard]
    apply List.ext_getElem
    · simp [List.length_eraseIdx, show r.count-1-age < r.count by omega]
    · intro i hi _
      have ic : i < r.count-1 := by simpa using hi
      have cap : i < s.capacity := by have := valid.2.1; omega
      simp only [get_view, List.getElem_eraseIdx, Ring.atForward]
      rw [shifted_lookup r.first s.capacity (r.count-1-age) age r.slots bound i cap]
      split <;> split <;> first | rfl | omega
  · simp [Ring.take, Ring.peek, guard, failure, live]

end RegScript.BankStorage
