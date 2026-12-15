import RegScript.FourHWire

/-! The native builder counts widths before laying out symbol storage. The
independent wire model appends each symbol to an array for its width. -/
namespace RegScript.FourHNative
open FourHWire

/-- Width zero omits the symbol. The 3-bit meta widths and the 4-bit data
widths are bounded by their input format before the native loop. -/
def histogram (widths : Array Nat) (limit : Nat) (count : Nat → Nat) (s : Nat) :
    Nat → Option (Nat → Nat)
  | 0 => some count
  | n+1 => do
    let w := widths[s]!
    guard (w ≤ limit)
    let next := if w = 0 then count else fun i => if i = w then count w+1 else count i
    histogram widths limit next (s+1) n

def rowCounts (rows : Code) (w : Nat) := (rows[w]?.getD #[]).size

private theorem counts_push {rows : Code} {w : Nat} (hw : w < rows.size) (sym : Nat) :
    rowCounts (rows.modify w (·.push sym)) =
      fun i => if i = w then rowCounts rows w+1 else rowCounts rows i := by
  funext i
  by_cases same : i = w
  · subst i; simp [rowCounts, Array.getElem_modify, hw]
  · simp [rowCounts, Array.getElem?_modify, same, Ne.symm same]

theorem histogram_eq (widths : Array Nat) (limit : Nat) (rows : Code)
    (size : rows.size = limit+1) (s n : Nat) :
    histogram widths limit (rowCounts rows) s n =
      (groupRows widths limit rows s n).map rowCounts := by
  induction n generalizing rows s with
  | zero => rfl
  | succ n ih =>
    by_cases valid : widths[s]! ≤ limit
    · by_cases zero : widths[s]! = 0
      · simp [histogram, groupRows, zero, guard, ih _ size]
      · have inRange : widths[s]! < rows.size := by omega
        simp only [histogram, groupRows, valid, guard, zero, if_false]
        simpa [counts_push inRange] using
          ih (rows.modify widths[s]! (·.push s)) (by simp [size]) (s+1)
    · simp [histogram, groupRows, valid, guard, failure]

theorem histogram_byWidth (widths : Array Nat) (limit : Nat) :
    histogram widths limit (fun _ => 0) 0 widths.size =
      (byWidth widths limit).map rowCounts := by
  unfold byWidth
  rw [← histogram_eq _ _ _ (by simp)]
  congr 1
  funext w
  by_cases bound : w < limit+1 <;> simp [rowCounts, bound]

end RegScript.FourHNative
