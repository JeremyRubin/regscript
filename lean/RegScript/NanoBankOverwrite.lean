import RegScript.Nano.Stack.PushedStore

namespace RegScript.NanoBase.OperandFrame.StoreFrame
open ReleaseMachine

theorem rowAge (b : BankRegion n cs) (f g : Frame n) (new old : Fin cs)
    (row : (b.slots new).get g=(b.slots old).get f) : b.atAge g new=b.atAge f old := by
  change (if _ then some (BankProgram.decodeRow 520 ((b.slots new).get g)) else none) = _
  rw [show g ((b.slots new).pin live)=f ((b.slots old).pin live) from congrFun row live,row]
  rfl

/-- WRITE on a full bank discards the oldest age. Exactly the old count
of rows is shifted. The bank remains full and other banks are unchanged. -/
theorem after_overwrite (state : Layout (size bs cs) m) (id : Fin bs) (src : Layout Width m)
    (f g : Frame m) (st : State) (v : Bank) (rep : StoreHolds (store bs cs) (state.get f) st)
    (has : st.banks[id.val]?=some v) (full : v.values.length=v.shape.capacity)
    (ins : WalkBank.Insertion src (state.inside (bank id cs).count) (WalkBank.rows state (bank id cs) v.values.length) v.values.length f g) :
    StoreHolds (store bs cs) (state.get g)
      {st with banks := st.banks.set id.val {v with values := v.values.drop 1++[valueOf src f]}} := by
  let b := bank id cs
  have alloc := rep.room id v has
  have positive : 0<v.values.length := by rw [full]; exact alloc.2.1
  have bound : v.values.length≤cs := by rw [full]; exact alloc.2.2.1
  have post := insertion_view state id _ src f g ins
  have len : (v.values.drop 1++[valueOf src f]).length=v.values.length := by simp;omega
  apply after_mutation state id f g st v _ _ rep has (by rw [len,full]; exact Nat.le_refl _) post
  · rw [len]
    have cap64 := (CandidateProbe.bits (fun j => state.get f (b.capacity j))).isLt
    change number (state.get f) b.capacity<2^64 at cap64
    rw [show number (state.get f) b.capacity=v.shape.capacity from rep.capacity id v has] at cap64
    exact number_of _ _ _ (by omega) (fun i => congrFun ins.length i)
  · intro i
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.reverse_drop,List.nil_append,List.cons_append]
    rcases i with ⟨k,within⟩
    cases k with
    | zero =>
      have head := WalkBank.newest state b src _ bound positive f g ins
      change (b.slots ⟨0,within⟩).get (state.get g)=WalkBank.occupiedRow (src.get f) at head
      have present : state.get g ((b.slots ⟨0,within⟩).pin live)=true := by
        simpa [WalkBank.occupiedRow,Layout.get] using congrFun head live
      simp [b,BankRegion.atAge,present,valueOf,head]
    | succ j =>
      simp only [List.getElem?_cons_succ,List.getElem?_take]
      by_cases fresh : j<v.values.length-1
      · rw [if_pos fresh]
        have moved := WalkBank.older state b src _ j bound (by omega) f g ins
        exact (rowAge b (state.get f) (state.get g) ⟨j+1,within⟩ ⟨j,by omega⟩ moved).trans (rep.ageAt id v has ⟨j,by omega⟩)
      · rw [if_neg fresh]
        let i : Fin cs := ⟨j+1,within⟩
        have old := rep.ageAt id v has i
        rw [List.getElem?_eq_none (by simp [i];omega)] at old
        exact (rowAge b _ _ i i (post.slots id i (.inr (by change v.values.length≤j+1;omega)))).trans old

end RegScript.NanoBase.OperandFrame.StoreFrame
