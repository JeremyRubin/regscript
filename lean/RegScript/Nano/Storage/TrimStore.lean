import RegScript.Nano.Segments.SegmentTrim
import RegScript.Nano.Stack.StackStages

namespace RegScript.NanoBase.WalkSegments
open OperandFrame CandidateProbe ReleaseMachine

def trimmed (id : Nat) (v : Bank) (remove : Nat) (st : State) := {st with banks:=st.banks.set id {v with values:=v.values.take (v.values.length-remove)}}

theorem trimFits (bs cs id : Nat) (st : State) (v : Bank) (seen : st.banks[id]?=some v) (remove : Nat) (fit : StoreFrame.fits bs cs st) :
    StoreFrame.fits bs cs (trimmed id v remove st) := by
  simp only [StoreFrame.fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at fit ⊢
  obtain ⟨ix,eq⟩ := List.getElem?_eq_some_iff.mp seen
  have valid := fit.2 v (eq ▸ List.getElem_mem ix)
  simp only [StoreFrame.validBank,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at valid
  refine ⟨⟨by simpa [trimmed] using fit.1.1,fit.1.2⟩,?_⟩
  intro b member
  rcases List.mem_or_eq_of_mem_set member with keep|rfl
  · exact fit.2 b keep
  · change StoreFrame.validBank cs {v with values:=v.values.take (v.values.length-remove)}=true
    simp only [StoreFrame.validBank,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.length_take]
    exact ⟨⟨by omega,valid.1.2⟩,fun x h => valid.2 x (List.mem_of_mem_take h)⟩

theorem trimStore (state : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (st : State) (v : Bank)
    (remove : Nat) (pos : 0<remove) (inside : remove≤v.values.length) (f : Frame m)
    (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st) (has : st.banks[id.val]?=some v)
    (bound : v.values.length<2^64) :
    let b := StoreFrame.bank id cs
    ∃ g, run (trim state b v.values.length remove) f=some g ∧
      StoreHolds (StoreFrame.store bs cs) (state.get g) (trimmed id.val v remove st) ∧
      ∀ j,StoreFrame.unrelated ((StoreFrame.store bs cs).embed state) id j → g j=f j := by
  dsimp only
  let n := v.values.length
  let b := StoreFrame.bank id cs
  have room := rep.room id v has
  have fits : n≤cs := Nat.le_trans room.1 room.2.2.1
  obtain ⟨g,ran,view,size,shifted,other⟩ := trim_eq state id n remove pos fits (by dsimp [n];omega) f
  refine ⟨g,ran,?_,other⟩
  have len : (v.values.take (n-remove)).length=n-remove := by simp [n]
  apply StoreFrame.after_mutation state id f g st v _ n rep has (by rw [len];dsimp [n];omega) view (size.trans len.symm)
  intro i
  by_cases validAge : i.val<n-remove
  · have h := shifted i (by omega)
    rw [dif_pos (by omega),Layout.inside_get,Layout.inside_get] at h
    rw [List.reverse_take,List.getElem?_drop,show v.values.length-(n-remove)=remove by dsimp [n];omega,
      Nat.add_comm remove i.val]
    exact (StoreFrame.rowAge b _ _ i _ h).trans (rep.ageAt id v has ⟨i.val+remove,by omega⟩)
  · rw [List.getElem?_eq_none (by rw [List.length_reverse,len];omega)]
    by_cases past : i.val<n
    · have h := shifted i past
      rw [dif_neg (by omega : ¬i.val+remove<n),Layout.inside_get] at h
      rw [BankRegion.atAge,show state.get g ((b.slots i).pin live)=false from congrFun h live];rfl
    · have old := rep.ageAt id v has i
      rw [List.getElem?_eq_none (by simp;change _≤i.val;omega)] at old
      exact (StoreFrame.rowAge b _ _ i i (view.slots id i (.inr (by omega)))).trans old

end RegScript.NanoBase.WalkSegments
