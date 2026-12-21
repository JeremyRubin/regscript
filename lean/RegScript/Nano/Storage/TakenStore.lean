import RegScript.Nano.Bank.Removal

namespace RegScript.NanoBase.OperandFrame.StoreFrame
open ReleaseMachine CandidateProbe

/-- ROLL removes one age from the main stack. Younger values keep their
old slots, older values move one slot toward age zero. -/
structure Taken (state : Layout (size bs cs) m) (id : Fin bs) (n age : Nat) (f g : Frame m) : Prop where
  view : PushView state id n f g
  count : number (state.get g) (bank id cs).count.pin=n-1
  moved : ∀ (i : Fin cs) (inside : i.val+1<n) (room : n≤cs),
    ((bank id cs).slots i).get (state.get g)=
      ((bank id cs).slots (if i.val<age then i else ⟨i.val+1,by omega⟩)).get (state.get f)
  empty : ∀ i : Fin cs,i.val=n-1 → state.get g (((bank id cs).slots i).pin live)=false

private theorem shifted (v : List α) (age i : Nat) (bound : age<v.length) (inside : i+1<v.length) :
    (v.eraseIdx (v.length-1-age)).reverse[i]?=v.reverse[if i<age then i else i+1]? := by
  let pick := v.length-1-age
  have take : pick<v.length := by dsimp [pick];omega
  have remain := List.length_eraseIdx_of_lt take
  rw [List.getElem?_reverse (by rw [remain];omega),remain,List.getElem?_eraseIdx,List.getElem?_reverse (by split <;>omega)]
  by_cases younger : i<age
  · rw [if_pos younger,if_neg (by omega),show v.length-1-1-i+1=v.length-1-i by omega]
  · rw [if_neg younger,if_pos (by omega),show v.length-1-1-i=v.length-1-(i+1) by omega]

theorem after_take (state : Layout (size bs cs) m) (id : Fin bs) (f g : Frame m) (st : State) (v : Bank) (age : Nat)
    (rep : StoreHolds (store bs cs) (state.get f) st) (has : st.banks[id.val]?=some v) (chosen : age<v.values.length)
    (took : Taken state id v.values.length age f g) :
    StoreHolds (store bs cs) (state.get g)
      {st with banks:=st.banks.set id.val {v with values:=v.values.eraseIdx (v.values.length-1-age)}} := by
  let b := bank id cs
  have alloc := rep.room id v has
  have bound := Nat.le_trans alloc.1 alloc.2.2.1
  have len := List.length_eraseIdx_of_lt (l:=v.values) (i:=v.values.length-1-age) (by omega)
  apply after_mutation state id f g st v _ _ rep has (by rw [len];omega) took.view (took.count.trans len.symm)
  intro i
  by_cases inside : i.val+1<v.values.length
  · rw [shifted v.values age i.val chosen inside]
    have pos := took.moved i inside bound
    by_cases under : i.val<age
    · simp only [if_pos under] at pos ⊢
      exact (rowAge b _ _ i i pos).trans (rep.ageAt id v has i)
    · simp only [if_neg under] at pos ⊢
      exact (rowAge b _ _ i _ pos).trans (rep.ageAt id v has ⟨i.val+1,by omega⟩)
  · rw [List.getElem?_eq_none (by rw [List.length_reverse,len];omega)]
    by_cases last : i.val=v.values.length-1
    · rw [BankRegion.atAge,took.empty i last];rfl
    · have beyond : v.values.length≤i.val := by omega
      have old := rep.ageAt id v has i
      rw [List.getElem?_eq_none (by simp;omega)] at old
      exact (rowAge b _ _ i i (took.view.slots id i (.inr beyond))).trans old

end RegScript.NanoBase.OperandFrame.StoreFrame
