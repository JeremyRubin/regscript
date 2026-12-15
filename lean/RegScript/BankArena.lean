import RegScript.BankStorage

/-! Relate per-slot storage to a single flat byte arena. Looking outside a
slot's stride returns zero in the projection; valid data never uses those
bytes. Physical writes leave every other slot and bank untouched. -/
namespace RegScript.BankStorage

abbrev Arena := Nat → UInt8

def slotBase (offset stride index : Nat) := offset + index * stride

def project (arena : Arena) (offset stride index : Nat) : Slot := fun i =>
  if i < stride then arena (slotBase offset stride index+i) else 0

def replaceSlot (arena : Arena) (offset stride index : Nat) (v : Slot) : Arena := fun a =>
  let start := slotBase offset stride index
  if start ≤ a ∧ a < start+stride then v (a-start) else arena a

theorem replace_outside (m : Arena) (offset stride index : Nat) (v : Slot) (a : Nat)
    (outside : a < slotBase offset stride index ∨ slotBase offset stride index + stride ≤ a) :
    replaceSlot m offset stride index v a = m a := by
  simp [replaceSlot, show ¬(slotBase offset stride index ≤ a ∧ a < slotBase offset stride index+stride) by omega]

theorem slots_disjoint {offset stride i j : Nat} (lt : i < j) :
    slotBase offset stride i + stride ≤ slotBase offset stride j := by
  have h := Nat.mul_le_mul_right stride lt
  simpa [slotBase, Nat.add_mul, Nat.add_assoc] using Nat.add_le_add_left h offset

theorem project_replace (m : Arena) (offset stride i j : Nat) (v : Slot)
    (bounded : ∀ k ≥ stride, v k = 0) :
    project (replaceSlot m offset stride i v) offset stride j =
      Deque.write (project m offset stride) i v j := by
  funext k
  by_cases same : j = i
  · subst j
    by_cases inside : k < stride
    · simp [Deque.write, project, replaceSlot, inside]
    · simp [Deque.write, project, inside, bounded k (by omega)]
  · simp only [Deque.write, if_neg same, project]
    split
    · rename_i inside
      apply replace_outside
      rcases Nat.lt_or_gt_of_ne same with lt | gt
      · have := slots_disjoint (offset := offset) (stride := stride) lt
        omega
      · have := slots_disjoint (offset := offset) (stride := stride) gt
        omega
    · rfl

theorem write_bounded (m : Arena) (offset slot : Nat) (s : Shape) (v : Bytes)
    (fits : s.accepts v = true) (k : Nat) (hk : s.stride ≤ k) :
    writeValue s (project m offset s.stride slot) v k = 0 := by
  have len : v.length ≤ s.width := by
    simp only [Shape.accepts, Bool.and_eq_true, decide_eq_true_eq] at fits
    exact fits.1
  cases hv : s.isVariable with
  | false =>
    have ge : v.length ≤ k := by simp [Shape.stride, hv] at hk; omega
    simp [writeValue, hv, List.getElem?_eq_none ge, project, Nat.not_lt.mpr hk]
  | true =>
    have stride : s.stride = s.width+2 := by simp [Shape.stride, hv]
    have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    have ge : v.length ≤ k-2 := by omega
    simp [writeValue, hv, h0, h1, List.getElem?_eq_none ge, project, Nat.not_lt.mpr hk]

theorem store_refines (m : Arena) (offset slot : Nat) (s : Shape) (v : Bytes)
    (fits : s.accepts v = true) :
    let before := project m offset s.stride
    let value := writeValue s (before slot) v
    project (replaceSlot m offset s.stride slot value) offset s.stride =
      Deque.write before slot value := by
  funext j
  exact project_replace _ _ _ _ _ _ (write_bounded m offset slot s v fits)

/-- Writing one declared bank leaves every backed byte of a later bank alone. -/
theorem other_bank (m : Arena) {offset cap stride slot other width j : Nat} (v : Slot)
    (inBank : slot < cap) (separate : offset + cap*stride ≤ other) :
    project (replaceSlot m offset stride slot v) other width j = project m other width j := by
  funext k
  simp only [project]
  split
  · apply replace_outside
    right
    have := slots_disjoint (offset := offset) (stride := stride) inBank
    simp only [slotBase] at *
    omega
  · rfl

end RegScript.BankStorage
