import RegScript.Nano.Batch.Bank

namespace RegScript.NanoBase.WalkBatch
open OperandFrame ReleaseMachine

/-- Bank IDs and ages can exceed the physical grid. On every represented
state the live-row test selects exactly the release bank's newest-first
age, including rejection of negative deltas, missing banks and cells. -/
theorem cellAt_peek (p : Ports n m bs cs) (f : Frame m) (st : State) (id : Nat) (age : Int)
    (grid : cs≤2^32) (rep : StoreHolds (StoreFrame.store bs cs) (p.state.get f) st)
    (fits : StoreFrame.fits bs cs st) :
    (cellAt p f id age).map (fun c => valueOf (c.row p) f)=
      (if 0≤age then (st.banks[id]?).bind (fun b => BankStorage.peek b.values age.toNat) else none) := by
  simp only [StoreFrame.fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at fits
  by_cases positive : 0≤age
  · rw [if_pos positive]
    have natural : (age.toNat : Int)=age := Int.toNat_of_nonneg positive
    by_cases idIn : id<bs
    · let bank : Fin bs := ⟨id,idIn⟩
      have installed : f (p.state.pin (StoreFrame.bank bank cs).present)=(st.banks[id]?).isSome := rep.installed bank
      cases old : st.banks[id]? with
      | none =>
        rw [old] at installed
        change f (p.state.pin (StoreFrame.bank bank cs).present)=false at installed
        unfold cellAt
        split <;> try rfl
        split <;> try rfl
        simp only [bank,installed,Bool.false_and,Bool.false_eq_true,if_false,Option.map_none,Option.bind_none]
      | some b =>
        rw [old] at installed
        change f (p.state.pin (StoreFrame.bank bank cs).present)=true at installed
        have bound := rep.room bank b old
        have within : b.values.length≤cs := by omega
        simp only [Option.bind_some,BankStorage.peek]
        by_cases live_ : age.toNat<b.values.length
        · let idx : Fin cs := ⟨age.toNat,by omega⟩
          let c : BankCell bs cs := ⟨bank,idx⟩
          let v := b.values.reverse[age.toNat]'(by simpa using live_)
          have bit : f ((c.row p).pin live)=true := (rep.occupied bank b old idx).trans (by simpa [idx] using (decide_eq_true live_))
          have value : valueOf (c.row p) f=v := rep.value bank b old idx live_
          have limits := fits.2 b (List.mem_of_getElem? old)
          simp only [StoreFrame.validBank,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at limits
          have member : v∈b.values := List.mem_reverse.mp (List.getElem_mem ..)
          have len : TapeInvocation.readWord f (rowSize (c.row p).pin)≤520 := by
            change number f (rowSize (c.row p).pin)≤520
            rw [value_length,value];exact limits.2 v member
          have cap : age≤(min (cs-1) (2^32-1) : Nat) := by omega
          rw [cellAt,if_pos ⟨positive,cap⟩,dif_pos idx.isLt,dif_pos idIn]
          change (if f (p.state.pin (StoreFrame.bank bank cs).present) && f ((c.row p).pin live) &&
            decide (TapeInvocation.readWord f (rowSize (c.row p).pin)≤520) then some c else none).map _=_
          rw [installed,bit,if_pos (by simp [len]),List.getElem?_eq_getElem (by simpa using live_)]
          exact congrArg some value
        · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt live_)]
          unfold cellAt
          split <;> try rfl
          split <;> try rfl
          rename_i inGrid
          let idx : Fin cs := ⟨age.toNat,inGrid⟩
          let c : BankCell bs cs := ⟨bank,idx⟩
          have empty : f ((c.row p).pin live)=false := (rep.occupied bank b old idx).trans (by simp [idx,live_])
          change (if _ && f ((c.row p).pin live) && _ then some c else none).map _=none
          simp [empty]
    · have missing : st.banks[id]?=none := List.getElem?_eq_none (by omega)
      rw [missing,Option.bind_none]
      unfold cellAt
      split <;> try rfl
      split <;> try rfl
  · rw [if_neg positive,cellAt,if_neg (by simp [positive])];rfl

end RegScript.NanoBase.WalkBatch
