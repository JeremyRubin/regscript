import RegScript.Nano.Stack.PushAges

namespace RegScript.NanoBase.OperandFrame
open ReleaseMachine
open BankProgram (decodeRow)

def BankRegion.atAge (b : BankRegion m cs) (f : Frame m) (i : Fin cs) :=
  if f ((b.slots i).pin live) then some (valueOf (b.slots i) f) else none

theorem StoreHolds.ageAt {s : MachineStore m bs cs} {st : State} (rep : StoreHolds s f st)
    (id : Fin bs) (v : Bank) (has : st.banks[id.val]?=some v) (i : Fin cs) :
    (s.bank id).atAge f i=v.values.reverse[i.val]? := by
  rw [BankRegion.atAge,rep.occupied id v has i]
  by_cases within : i.val<v.values.length
  · rw [List.getElem?_eq_getElem (by simpa using within),if_pos (by simpa using within),rep.value id v has i within]
  · rw [if_neg (by simpa using within),List.getElem?_eq_none (by simp; omega)]

theorem age_observes (b : BankRegion m cs) (f : Frame m) (v : Bank) (i : Fin cs)
    (same : b.atAge f i=v.values.reverse[i.val]?) :
    f ((b.slots i).pin live)=decide (i.val<v.values.length) ∧
      ∀ h : i.val<v.values.length,valueOf (b.slots i) f=v.values.reverse[i.val]'(by simpa using h) := by
  by_cases inRange : i.val<v.values.length
  · rw [BankRegion.atAge,List.getElem?_eq_getElem (by simpa using inRange)] at same
    cases occupied : f ((b.slots i).pin live) <;> simp [occupied,inRange] at same ⊢
    exact fun _ => same
  · rw [BankRegion.atAge,List.getElem?_eq_none (by simp; omega)] at same
    cases occupied : f ((b.slots i).pin live) <;> simp [occupied,inRange] at same ⊢

private theorem age_eq (s : MachineStore m bs cs) (id : Fin bs) (j : Fin cs) (f g : Frame m)
    (same : ((s.bank id).slots j).get g=((s.bank id).slots j).get f) :
    (s.bank id).atAge g j=(s.bank id).atAge f j := by
  unfold BankRegion.atAge
  rw [show g (((s.bank id).slots j).pin live)=f (((s.bank id).slots j).pin live) from congrFun same live]
  simp [valueOf,same]

/-- A published head plus a one-position shift implements append to the
oldest-first release list, including the occupied prefix and unused
slots after the new count. -/
theorem pushed_ages (state : Layout (StoreFrame.size bs cs) m) (id : Fin bs)
    (st : State) (f g : Frame m) (src : Layout Width m) (v : Bank)
    (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st) (has : st.banks[id.val]?=some v)
    (bound : v.values.length+1≤cs) :
    let b := StoreFrame.bank id cs
    WalkBank.Insertion src (state.inside b.count) (WalkBank.rows state b (v.values.length+1)) (v.values.length+1) f g →
      (∀ j : Fin cs,v.values.length+1≤j.val → (b.slots j).get (state.get g)=(b.slots j).get (state.get f)) →
      ∀ i : Fin cs, b.atAge (state.get g) i=(v.values++[valueOf src f]).reverse[i.val]? := by
  intro b ins same i
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  cases i with
  | mk k within =>
    cases k with
    | zero =>
      have head := WalkBank.newest state b src _ bound (by omega) f g ins
      change (b.slots ⟨0,within⟩).get (state.get g)=WalkBank.occupiedRow (src.get f) at head
      have live_ : state.get g ((b.slots ⟨0,within⟩).pin live)=true := by
        simpa [WalkBank.occupiedRow,Layout.get] using congrFun head live
      simp [BankRegion.atAge,live_,valueOf,head]
    | succ j =>
      simp only [List.getElem?_cons_succ]
      by_cases fresh : j<v.values.length
      · let prev : Fin cs := ⟨j,by omega⟩
        have old := rep.ageAt id v has prev
        have moved := WalkBank.older state b src _ j bound (by omega) f g ins
        change (b.slots ⟨j+1,within⟩).get (state.get g)=(b.slots prev).get (state.get f) at moved
        change b.atAge (state.get g) ⟨j+1,within⟩=v.values.reverse[j]?
        rw [←old]
        change (if _ then some (decodeRow 520 ((b.slots _).get _)) else none)=_
        rw [show state.get g ((b.slots ⟨j+1,within⟩).pin live)=state.get f ((b.slots prev).pin live) from congrFun moved live,moved]
        rfl
      · have old := rep.ageAt id v has ⟨j+1,within⟩
        rw [List.getElem?_eq_none (by simp; omega)] at old
        rw [List.getElem?_eq_none (by simp; omega)]
        exact (age_eq _ _ _ _ _ (same ⟨j+1,within⟩ (by change v.values.length+1≤j+1; omega))).trans old

end RegScript.NanoBase.OperandFrame
