import RegScript.Nano.Bank.Overwrite
import RegScript.Nano.Stack.PopRows

namespace RegScript.NanoBase.OperandFrame.StoreFrame
open ReleaseMachine CandidateProbe

/-- Physical observations of a pop, with independent cases for removal
from the newest and oldest ends. Both leave an empty row at the old end. -/
structure Removal (state : Layout (size bs cs) m) (id : Fin bs) (n : Nat) (oldest : Bool) (f g : Frame m) : Prop where
  view : PushView state id n f g
  count : number (state.get g) (bank id cs).count.pin=n-1
  moved : ∀ (i : Fin cs) (inside : i.val+1<n) (room : n≤cs),
    ((bank id cs).slots i).get (state.get g)=((bank id cs).slots (if oldest then i else ⟨i.val+1,by omega⟩)).get (state.get f)
  empty : ∀ i : Fin cs,i.val=n-1 → state.get g (((bank id cs).slots i).pin live)=false

theorem after_pop (state : Layout (size bs cs) m) (id : Fin bs) (oldest : Bool)
    (f g : Frame m) (st : State) (v : Bank) (rep : StoreHolds (store bs cs) (state.get f) st)
    (has : st.banks[id.val]?=some v) (nonempty : 0<v.values.length)
    (removed : Removal state id v.values.length oldest f g) :
    StoreHolds (store bs cs) (state.get g)
      {st with banks := st.banks.set id.val {v with values := if oldest then v.values.drop 1 else v.values.dropLast}} := by
  let b := bank id cs
  have alloc := rep.room id v has
  have room := Nat.le_trans alloc.1 alloc.2.2.1
  have len : (if oldest then v.values.drop 1 else v.values.dropLast).length=v.values.length-1 := by cases oldest <;> simp
  apply after_mutation state id f g st v _ _ rep has (by rw [len];omega) removed.view (removed.count.trans len.symm)
  intro i
  by_cases old : i.val+1<v.values.length
  · have moved := removed.moved i old room
    cases branch : oldest
    · simp only [branch,Bool.false_eq_true,if_false] at moved ⊢
      rw [←List.tail_reverse,List.getElem?_tail]
      exact (rowAge b _ _ i _ moved).trans (rep.ageAt id v has ⟨i.val+1,by omega⟩)
    · simp only [branch,if_true] at moved ⊢
      rw [List.reverse_drop,List.getElem?_take_of_lt (by omega)]
      exact (rowAge b _ _ i i moved).trans (rep.ageAt id v has i)
  · rw [List.getElem?_eq_none (by rw [List.length_reverse,len];omega)]
    by_cases last : i.val=v.values.length-1
    · rw [BankRegion.atAge,removed.empty i last];rfl
    · have beyond : v.values.length≤i.val := by omega
      have originally := rep.ageAt id v has i
      rw [List.getElem?_eq_none (by simp;omega)] at originally
      exact (rowAge b _ _ i i (removed.view.slots id i (.inr beyond))).trans originally

end RegScript.NanoBase.OperandFrame.StoreFrame
