import RegScript.FourHFlatRead
import RegScript.FourHHistogram

namespace RegScript.FourHNative
open FourHWire

private theorem offset_mono (count : Nat → Nat) {i j : Nat} (h : i ≤ j) :
    symbolOffset count i ≤ symbolOffset count j := by
  induction j with
  | zero =>
    have eq : i = 0 := by omega
    simp [eq]
  | succ j ih =>
    by_cases last : i = j+1
    · simp [last]
    · have := ih (by omega)
      simp only [symbolOffset]; omega

private theorem offset_disjoint (count : Nat → Nat) {i j a b : Nat} (diff : i ≠ j)
    (ac : a < count i) (bc : b < count j) :
    symbolOffset count i+a ≠ symbolOffset count j+b := by
  rcases Nat.lt_or_gt_of_ne diff with lt | gt
  · have h := offset_mono count (i := i+1) (j := j) lt
    simp only [symbolOffset] at h; omega
  · have h := offset_mono count (i := j+1) (j := i) gt
    simp only [symbolOffset] at h; omega

structure Packed where
  next : Nat → Nat
  data : Nat → Nat

def Packed.insert (p : Packed) (w sym : Nat) : Packed :=
  ⟨fun i => if i = w then p.next w+1 else p.next i,
   fun i => if i = p.next w then sym else p.data i⟩

private def SlotMap (count : Nat → Nat) (p : Packed) (rows : Code) : Prop :=
  (∀ w, p.next w = symbolOffset count w + rowCounts rows w) ∧
  ∀ w i, i < rowCounts rows w →
    p.data (symbolOffset count w+i) = (rows[w]?.getD #[])[i]!

private theorem row_push (rows : Code) (w sym j : Nat) (hw : w < rows.size) :
    ((rows.modify w (·.push sym))[j]?.getD #[]) =
      if j = w then (rows[w]?.getD #[]).push sym else rows[j]?.getD #[] := by
  by_cases h : j = w
  · subst j; simp [hw, Array.getElem_modify]
  · simp [Array.getElem?_modify, h, Ne.symm h]

private theorem insert_eq {count : Nat → Nat} {p : Packed} {rows : Code}
    (rep : SlotMap count p rows) (bound : ∀ i, rowCounts rows i ≤ count i)
    (w sym : Nat) (hw : w < rows.size) (space : rowCounts rows w < count w) :
    SlotMap count (p.insert w sym) (rows.modify w (·.push sym)) := by
  constructor
  · intro j
    by_cases h : j = w <;> simp [Packed.insert, rowCounts, row_push _ _ _ _ hw, h, rep.1, Nat.add_assoc]
  · intro j i live
    by_cases h : j = w
    · subst j
      simp [rowCounts, Array.getElem_modify, hw] at live
      rw [row_push _ _ _ _ hw, if_pos rfl]
      by_cases last : i = rowCounts rows w
      · subst i
        simp [Packed.insert, rep.1, rowCounts]
      · have inside : i < rowCounts rows w := by
          simp [rowCounts, hw] at last ⊢; omega
        have hi : i < (rows[w]?.getD #[]).size := inside
        have hp : i < ((rows[w]?.getD #[]).push sym).size := by simp; omega
        rw [getElem!_pos ((rows[w]?.getD #[]).push sym) i hp, Array.getElem_push_lt hi]
        simp [Packed.insert, rep.1, last, rep.2 w i inside, hi]
    · simp only [rowCounts, row_push _ _ _ _ hw, h, if_false] at live
      have loc := offset_disjoint count h (Nat.lt_of_lt_of_le live (bound j)) space
      simp [Packed.insert, rep.1, loc, row_push _ _ _ _ hw, h, rep.2 j i live]

private theorem group_limits (widths : Array Nat) (limit : Nat) (s n : Nat)
    (rows result : Code) (validSize : rows.size = limit+1)
    (ok : groupRows widths limit rows s n = some result) :
    result.size = rows.size ∧ ∀ w, rowCounts rows w ≤ rowCounts result w := by
  induction n generalizing s rows with
  | zero =>
    have eq : rows = result := by simpa [groupRows] using ok
    simp [eq]
  | succ n ih =>
    let w := widths[s]!
    by_cases valid : w ≤ limit
    · by_cases nilWidth : w = 0
      · apply ih (s+1) rows validSize
        simpa [groupRows, w, nilWidth, guard, valid] using ok
      · let more := rows.modify w (·.push s)
        have hw : w < rows.size := by omega
        have next : groupRows widths limit more (s+1) n = some result := by
          simpa [groupRows, more, show widths[s]! ≤ limit from valid,
            show widths[s]! ≠ 0 from nilWidth, guard, w] using ok
        have h := ih (s+1) more (by simp [more, validSize]) next
        refine ⟨by simpa [more] using h.1, fun j => Nat.le_trans ?_ (h.2 j)⟩
        by_cases same : j = w <;> simp [more, rowCounts, row_push _ _ _ _ hw, same]
    · simp [groupRows, guard, failure, show ¬widths[s]! ≤ limit from valid] at ok

/-- Iterate in original symbol order, writing into the flat directory at
the offset for the symbol width and advancing that offset after the write. -/
def distribute (widths : Array Nat) (s : Nat) (p : Packed) : Nat → Packed
  | 0 => p
  | n+1 =>
    let w := widths[s]!
    distribute widths (s+1) (if w = 0 then p else p.insert w s) n

private theorem distribute_eq (widths : Array Nat) (limit : Nat) (s n : Nat)
    (rows result : Code) (validSize : rows.size = limit+1) (p : Packed)
    (rep : SlotMap (rowCounts result) p rows)
    (ok : groupRows widths limit rows s n = some result) :
    SlotMap (rowCounts result) (distribute widths s p n) result := by
  induction n generalizing s rows p with
  | zero =>
    have same : rows = result := by simpa [groupRows] using ok
    simpa [distribute, same] using rep
  | succ n ih =>
    let w := widths[s]!
    by_cases valid : w ≤ limit
    · by_cases nilWidth : w = 0
      · simp only [distribute, show widths[s]! = 0 from nilWidth, if_true]
        apply ih (s+1) rows validSize p rep
        simpa [groupRows, show widths[s]! = 0 from nilWidth, guard] using ok
      · have hw : w < rows.size := by omega
        let more := rows.modify w (·.push s)
        have next : groupRows widths limit more (s+1) n = some result := by
          simpa [groupRows, more, show widths[s]! ≤ limit from valid,
            show widths[s]! ≠ 0 from nilWidth, guard, w] using ok
        have bound := (group_limits widths limit s (n+1) rows result validSize ok).2
        have later := (group_limits widths limit (s+1) n more result (by simp [more, validSize]) next).2 w
        have room : rowCounts rows w < rowCounts result w := by
          simp [more, rowCounts, Array.getElem_modify, hw] at later
          simpa [rowCounts, hw, Nat.succ_le_iff] using later
        simp only [distribute, show widths[s]! ≠ 0 from nilWidth, if_false]
        exact ih (s+1) more (by simp [more, validSize]) (p.insert w s)
          (insert_eq rep bound w s hw room) next
    · simp [groupRows, guard, failure, show ¬widths[s]! ≤ limit from valid] at ok

/-- Native stable counting sort: collect counts, initialize one absolute
offset per width, and scatter every present symbol into its row. -/
def packWidths (widths : Array Nat) (limit : Nat) : Option FlatCode := do
  let count ← histogram widths limit (fun _ => 0) 0 widths.size
  let packed := distribute widths 0 ⟨symbolOffset count, fun _ => 0⟩ widths.size
  return ⟨count, packed.data⟩

theorem packWidths_represents {widths : Array Nat} {limit : Nat} {rows : Code}
    (ok : byWidth widths limit = some rows) :
    ∃ f, packWidths widths limit = some f ∧ f.represents rows := by
  unfold packWidths
  rw [histogram_byWidth, ok]
  refine ⟨⟨rowCounts rows, (distribute widths 0 ⟨symbolOffset (rowCounts rows), fun _ => 0⟩ widths.size).data⟩, rfl, ?_⟩
  let init : Code := Array.replicate (limit+1) #[]
  have empty (w : Nat) : rowCounts init w = 0 := by
    by_cases h : w < limit+1 <;> simp [init, rowCounts, h]
  have startMap : SlotMap (rowCounts rows) ⟨symbolOffset (rowCounts rows), fun _ => 0⟩ init :=
    ⟨fun w => by simp [empty], fun w i h => by simp [empty] at h⟩
  have final := distribute_eq widths limit 0 widths.size init rows (by simp [init]) _ startMap ok
  refine ⟨fun _ => rfl, ?_⟩
  intro w i hi
  have live : w < rows.size := by
    by_cases inside : w < rows.size
    · exact inside
    · simp [rowCounts, inside] at hi
  have read := final.2 w i hi
  simpa [live, Array.getD, show i < rows[w].size by simpa [rowCounts, live] using hi] using read

theorem packWidths_reject {widths : Array Nat} {limit : Nat} (bad : byWidth widths limit = none) :
    packWidths widths limit = none := by simp [packWidths, histogram_byWidth, bad]

theorem byWidth_shape {widths : Array Nat} {limit : Nat} {rows : Code}
    (ok : byWidth widths limit = some rows) : rows.size = limit+1 ∧ rowCounts rows 0 = 0 := by
  let init : Code := Array.replicate (limit+1) #[]
  have h := group_limits widths limit 0 widths.size init rows (by simp [init]) ok
  refine ⟨by simpa [init] using h.1, ?_⟩
  suffices keep : ∀ n s (r : Code), groupRows widths limit r s n = some rows →
      rowCounts rows 0 = rowCounts r 0 by
    simpa [init, rowCounts] using keep widths.size 0 init ok
  intro n
  induction n with
  | zero => intro s r eq; simpa [groupRows] using congrArg (Option.map (rowCounts · 0)) eq.symm
  | succ n ih =>
    intro s r eq
    by_cases bound : widths[s]! ≤ limit
    · by_cases zero : widths[s]! = 0
      · apply ih (s+1) r
        simpa [groupRows, zero, guard] using eq
      · have next := ih (s+1) (r.modify widths[s]! (·.push s)) (by simpa [groupRows, bound, zero, guard] using eq)
        simpa [rowCounts, Array.getElem?_modify, zero] using next
    · simp [groupRows, bound, guard, failure] at eq

end RegScript.FourHNative
