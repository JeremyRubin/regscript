import RegScript.Nano.Stack.PushedStore

namespace RegScript.NanoBase.WalkValue
open OperandFrame ControlBranch ReleaseMachine

private theorem sourcePush (st : State) (bytes : Bytes) (b : Bank) (has : st.banks[0]?=some b) :
    ReleaseMachine.write 15 bytes st=if b.shape.accepts bytes && b.values.length<b.shape.capacity then
      some ((),{st with banks := st.banks.set 0 {b with values := b.values++[bytes]}}) else none := by
  have first : bank 0 st=some (b,st) := by simp [bank,has]
  simp only [ReleaseMachine.write,if_true,ReleaseMachine.push,bind,StateT.bind,first,Option.bind_some]
  by_cases room : b.values.length<b.shape.capacity
  · cases fits : b.shape.accepts bytes <;>
      simp only [BankStorage.push,room,fits,decide_true,Bool.false_or,Bool.and_true,guard,↓reduceIte,
        Bool.false_eq_true,bind] <;> rfl
  · simp only [BankStorage.push,room,decide_false,Bool.false_or,Bool.and_false,guard,Bool.false_eq_true,if_false,bind]; rfl

private theorem slot_rows (state : Layout (StoreFrame.size bs cs) m) (src : Layout Width m) (stack : 0<bs)
    (off : before src state) (used : Nat) :
    (src::WalkBank.rows state (StoreFrame.bank ⟨0,stack⟩ cs) used).Pairwise before := by
  let b := StoreFrame.bank (⟨0,stack⟩ : Fin bs) cs
  let slots := fun i => state.inside (b.slots i)
  have all := (StoreFrame.writer_apart bs cs stack state src off (fun _ => src.pin live)).slots
  change (src::(List.finRange cs).map slots).Pairwise before at all
  exact all.sublist (List.Sublist.cons_cons src ((List.take_sublist used (List.finRange cs)).map slots))

/-- Running a stack destination on arbitrary caller pins matches release
rejection or produces its complete poststate and preserves every pin
outside the register, bank-zero count and bank-zero value rows. -/
theorem write_stack (state : Layout (StoreFrame.size bs cs) m) (src : Layout Width m) (stack : 0<bs)
    (f : Frame m) (st : State) (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st)
    (off : before src state) :
    match ReleaseMachine.write 15 (valueOf src f) st with
    | none => eval (write state src stack 15) f=none
    | some (_,next) => ∃ g,eval (write state src stack 15) f=some g ∧
        StoreHolds (StoreFrame.store bs cs) (state.get g) next ∧ ∀ j,StoreFrame.unrelated ((StoreFrame.store bs cs).embed state) ⟨0,stack⟩ j → g j=f j := by
  let id : Fin bs := ⟨0,stack⟩
  let b := StoreFrame.bank id cs
  let v := valueOf src f
  have present : f (state.pin b.present)=st.banks[0]?.isSome := rep.installed id
  have ask : eval (write state src stack 15) f=if f (state.pin b.present) then
      (if number f (state.inside b.count).pin≤cs then
        eval (WalkBank.push state b src (number f (state.inside b.count).pin) false fun _ => .skip) f else none) else none := rfl
  cases recorded : st.banks[0]? with
  | none =>
    have reject : ReleaseMachine.write 15 v st=none := by
      have gone : bank 0 st=none := by simp [bank,recorded]
      simp only [ReleaseMachine.write,if_true,ReleaseMachine.push,bind,StateT.bind,gone,Option.bind_none]
    rw [reject,ask,present,recorded]; rfl
  | some current =>
    have room := rep.room id current recorded
    have count : number f (state.inside b.count).pin=current.values.length := rep.count id current recorded
    have check := WalkBank.push_eq state b src current.values.length current.shape f (rep.capacity id current recorded)
      (rep.width id current recorded) (rep.variableWidth id current recorded)
      ⟨room.2.1,room.2.2⟩ (slot_rows state src stack off (current.values.length+1))
    have entry : eval (write state src stack 15) f=
        if current.shape.accepts v && current.values.length<current.shape.capacity then
          WalkBank.placed (state.inside b.count) src (WalkBank.rows state b (current.values.length+1)) (current.values.length+1) f else none := by
      rw [ask,present,recorded,count,if_pos (by rfl),if_pos (Nat.le_trans room.1 room.2.2.1)]
      exact check
    rw [sourcePush st v current recorded]
    by_cases ok : (current.shape.accepts v && decide (current.values.length<current.shape.capacity))=true
    · have space : current.values.length<current.shape.capacity := by
        by_cases lt : current.values.length<current.shape.capacity
        · exact lt
        · simp [lt] at ok
      rw [if_pos ok]; rw [if_pos ok] at entry
      have bound : current.values.length+1≤cs := Nat.le_trans space room.2.2.1
      have rs := WalkBank.row_count state b (current.values.length+1) bound
      have nonempty : WalkBank.rows state b (current.values.length+1)≠[] := by intro e; rw [e] at rs; simp at rs
      have outside (r) (mem : r∈WalkBank.rows state b (current.values.length+1)) : before r (state.inside b.count) := by
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
        exact embedding_before state _ _ (StoreFrame.slot_count_off id id i)
      obtain ⟨g,placed,ins⟩ := WalkBank.placed_eq src _ _ _ f nonempty (slot_rows state src stack off _) outside
      refine ⟨g,entry.trans placed,StoreFrame.after_push state id src f g st current rep recorded space ins,?_⟩
      intro j free
      exact WalkBank.keep_pin state b src _ f g ins j free.2.1 (fun k _ => free.2.2 k)
    · rw [if_neg ok]; simpa only [if_neg ok] using entry

theorem outside_writer (state : Layout (StoreFrame.size bs cs) m) (stack : 0<bs) (j : Fin m)
    (away : state.localPin j=none) : StoreFrame.unrelated ((StoreFrame.store bs cs).embed state) ⟨0,stack⟩ j := by
  refine ⟨fun _ => ?_,?_,fun _ => ?_⟩ <;> simp [MachineStore.embed,BankRegion.embed,embedding,away]

/-- The shared scalar writer handles all register, stack and reserved
destination codes. Every successful branch preserves the store
invariant and every caller pin outside the machine. -/
theorem write_source (state : Layout (StoreFrame.size bs cs) m) (src : Layout Width m) (stack : 0<bs)
    (dst : Nat) (f : Frame m) (st : State) (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st)
    (off : before src state) (bounded : (valueOf src f).length≤520) :
    match ReleaseMachine.write dst (valueOf src f) st with
    | none => eval (write state src stack dst) f=none
    | some (_,next) => ∃ g,eval (write state src stack dst) f=some g ∧
        StoreHolds (StoreFrame.store bs cs) (state.get g) next ∧ ∀ j,StoreFrame.unrelated ((StoreFrame.store bs cs).embed state) ⟨0,stack⟩ j → g j=f j := by
  by_cases reg : dst<15
  · obtain ⟨g,s,ran,model,data,keep⟩ := write_register state src stack ⟨dst,reg⟩ f st rep off bounded
    rw [model]
    exact ⟨g,ran,data,fun j h => keep j (h.1 ⟨dst,reg⟩)⟩
  · by_cases last : dst=15
    · subst dst; exact write_stack state src stack f st rep off
    · have bad : ReleaseMachine.write dst (valueOf src f) st=none := by
        simp only [ReleaseMachine.write,if_neg last,guard,reg,false_and,if_false]; rfl
      rw [bad]; simp [write,reg,last,fail,eval,run]

end RegScript.NanoBase.WalkValue
