import RegScript.Nano.Bank.Replace

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkBank
open OperandFrame ControlBranch ReleaseMachine

def prepended (id : Nat) (v : Bank) (x : Bytes) (st : State) : State :=
  {st with banks := st.banks.set id {v with values := x::v.values}}

theorem front_source (raw : Nat) (v : Bank) (dst : Fin 15) (st : State) (kind : Nat) (ord : Option Nat)
    (age : Option ReleaseControl.BankAge) (flag : front kind raw = true)
    (has : st.banks[raw &&& 0xbf]?=some v) :
    (bankOp ord dst.val kind raw age st).map Prod.snd=
      if v.values.length<v.shape.capacity ∧ v.shape.accepts (st.registers dst) then
        (WalkMeter.chargeState st (VM.units (st.registers dst).length) 0).map
          (prepended (raw &&& 0xbf) v (st.registers dst))
      else none := by
  let id := raw &&& 0xbf
  let x := st.registers dst
  let paid := WalkMeter.paid st (VM.units x.length) 0
  have count : bankCount id st=some (v.values.length,st) := by
    change ((bank id st).bind fun q => some (q.1.values.length,q.2))=_
    rw [show bank id st=some (v,st) by simp [bank,id,has]];rfl
  have normal : bankOp ord dst.val kind raw age st=
      ((debit (VM.units x.length) st).bind fun q => ReleaseMachine.pushFront id x q.2) := by
    unfold front at flag
    unfold id at count
    simp only [bankOp,flag,dst.isLt,guard,if_true,bind,StateT.bind,pure,StateT.pure,Option.bind_some,count,
      registerSource]
    rfl
  rw [normal,WalkMeter.chargeState]
  by_cases fuel : VM.units x.length≤st.remaining
  · have charge : debit (VM.units x.length) st=some ((),paid) := by simp [debit,fuel,paid,WalkMeter.paid]
    have got : bank id paid=some (v,paid) := by simp [bank,paid,WalkMeter.paid,id,has]
    rw [charge,Option.bind_some,if_pos fuel]
    simp only [ReleaseMachine.pushFront,bind,StateT.bind,got,Option.bind_some,guard]
    split <;> rfl
  · rw [show debit (VM.units x.length) st=none by simp [debit,fuel],Option.bind_none,Option.map_none,if_neg fuel]
    split <;> rfl

theorem fitPrepended (bs cs id : Nat) (st : State) (v : Bank) (has : st.banks[id]?=some v)
    (fit : StoreFrame.fits bs cs st) (x : Bytes) (width : x.length≤520) (space : v.values.length<v.shape.capacity) :
    StoreFrame.fits bs cs (prepended id v x st) := by
  simp only [StoreFrame.fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at fit ⊢
  obtain ⟨ix,eq⟩ := List.getElem?_eq_some_iff.mp has
  have valid := fit.2 v (eq ▸ List.getElem_mem ix)
  refine ⟨⟨by simpa [prepended] using fit.1.1,fit.1.2⟩,?_⟩
  intro b installed
  rcases List.mem_or_eq_of_mem_set installed with keep|rfl
  · exact fit.2 b keep
  · simp [StoreFrame.validBank] at valid ⊢
    exact ⟨⟨space,valid.1.2⟩,width,valid.2⟩

/-- Only the first unused age and the count are changed. -/
theorem front_effect (state : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (dst : Fin 15)
    (f : Frame m) (st : State) (v : Bank) (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st)
    (has : st.banks[id.val]?=some v) (space : v.values.length<v.shape.capacity)
    (bound : v.values.length<cs) :
    let r := state.inside ((StoreFrame.store bs cs).register dst)
    let b := StoreFrame.bank id cs
    let slot := state.inside (b.slots ⟨v.values.length,bound⟩)
    ∃ g, placed (state.inside b.count) r [slot] (v.values.length+1) f=some g ∧
      StoreHolds (StoreFrame.store bs cs) (state.get g) (prepended id.val v (st.registers dst) st) ∧
      ∀ j,StoreFrame.unrelated ((StoreFrame.store bs cs).embed state) id j → g j=f j := by
  intro r b slot
  let age : Fin cs := ⟨v.values.length,bound⟩
  have apart : before r slot := embedding_before state _ _ (StoreFrame.register_slot_before dst id age)
  have off : before slot (state.inside b.count) := embedding_before state _ _ (StoreFrame.slot_count_off id id age)
  obtain ⟨g,ran,ins⟩ := placed_eq r (state.inside b.count) [slot] (v.values.length+1) f
    (by simp) (by simp [apart]) (by simpa using off)
  have keep (j) (ct : (state.inside b.count).localPin j=none) (row : slot.localPin j=none) :
      g j=f j := ins.outside j ct (by simpa using row)
  refine ⟨g,ran,?_,fun j free => keep j free.2.1 (free.2.2 age)⟩
  have view := StoreFrame.mutation_view state id (v.values.length+1) f g (by
    intro j ct rows
    apply keep
    · simp [Layout.inside,state.read_pin,b,ct]
    · simp [slot,b,Layout.inside,state.read_pin]
      exact rows age (by simp [age]))
  apply StoreFrame.after_mutation state id f g st v (st.registers dst::v.values) _ rep has space view
  · have cap64 := (CandidateProbe.bits (fun j => state.get f (b.capacity j))).isLt
    change number (state.get f) b.capacity<2^64 at cap64
    rw [show number (state.get f) b.capacity=v.shape.capacity from rep.capacity id v has] at cap64
    apply number_of _ _ _ (by simp;omega)
    intro i; exact congrFun ins.length i
  · intro i
    rw [List.reverse_cons]
    by_cases eq : i=age
    · subst i
      have get : (b.slots age).get (state.get g)=occupiedRow (r.get f) := (List.cons.inj ins.contents).1
      have live_ : state.get g ((b.slots age).pin live)=true := (congrFun get live).trans (by simp [occupiedRow])
      change b.atAge (state.get g) age=_
      rw [BankRegion.atAge,live_,if_pos rfl,List.getElem?_append_right (by simp [age])]
      simp [age,valueOf] at get ⊢
      exact (congrArg (BankProgram.decodeRow 520) get).trans ((occupiedRow_value _).trans (rep.reg dst))
    · have row : (b.slots i).get (state.get g)=(b.slots i).get (state.get f) :=
        funext fun k => keep _ (embedding_before state _ _ (StoreFrame.slot_count_off id id i) k)
          (embedding_before state _ _ (StoreFrame.slots_before id i age eq) k)
      have same : b.atAge (state.get g) i=b.atAge (state.get f) i := by
        unfold BankRegion.atAge
        rw [show state.get g ((b.slots i).pin live)=state.get f ((b.slots i).pin live) from congrFun row live]
        simp [valueOf,row]
      change b.atAge (state.get g) i=_
      have old : b.atAge (state.get f) i=v.values.reverse[i.val]? := rep.ageAt id v has i
      rw [same,old]
      have ne : i.val≠v.values.length := fun h => eq (Fin.ext h)
      by_cases inside : i.val<v.values.length
      · rw [List.getElem?_append_left (by simpa using inside)]
      · rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by simp;omega)]

theorem frontPlan (state : Layout (StoreFrame.size bs cs) m) (bytes : UlebSelect.BytePins m) (fee : Nat → Body m)
    (id : Fin bs) (dst : Fin 15) (pc w : Nat) (f : Frame m) (st : State) (v : Bank)
    (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st) (has : st.banks[id.val]?=some v) :
    let reg := state.inside ((StoreFrame.store bs cs).register dst)
    let x := st.registers dst
    let b := StoreFrame.bank id cs
    eval (use state bytes fee reg 7 pc w false id.val) f =
      if bound : v.values.length<cs then
        if v.values.length<v.shape.capacity ∧ v.shape.accepts x then
          (run (fee (VM.units x.length)) f).bind
            (placed (state.inside b.count) reg [state.inside (b.slots ⟨v.values.length,bound⟩)] (v.values.length+1))
        else none
      else none := by
  intro reg x b
  rw [use_installed state bytes fee reg _ pc w false id f st v rep has]
  change eval (pushFront state b reg v.values.length fee) f=_
  rw [pushFront]
  by_cases bound : v.values.length<cs
  · rw [dif_pos bound,dif_pos bound]
    have room := rep.room id v has
    have capacity : number f (fun i => state.pin (b.capacity i))=v.shape.capacity := rep.capacity id v has
    change (if number f (fun i => state.pin (b.capacity i))≤cs then eval _ f else none)=_
    rw [capacity,if_pos room.2.2.1]
    unfold number at capacity
    rw [capacity]
    by_cases space : v.values.length<v.shape.capacity
    · simp only [space,if_true,true_and]
      have len : number f (rowSize reg.pin)=x.length :=
        (value_length reg f).trans (congrArg List.length (rep.reg dst))
      rw [withWidth_eq _ (fun i => state.pin (b.width i)) (state.pin b.variableWidth) _ v.shape x f len (rep.width id v has) (rep.variableWidth id v has) room.2.2.2]
      split
      · let age : Fin cs := ⟨v.values.length,bound⟩
        have off : before reg (state.inside (b.slots age)) :=
          embedding_before state _ _ (StoreFrame.register_slot_before dst id age)
        exact publish (state.inside b.count) reg [state.inside (b.slots age)] _ _ f (by simp [off])
      · rfl
    · simp only [space,if_false,false_and];rfl
  · rw [dif_neg bound,dif_neg bound];rfl

end RegScript.NanoBase.WalkBank
