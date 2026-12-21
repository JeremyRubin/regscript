import RegScript.Nano.Bank.PushSource
import RegScript.Nano.Bank.Selection
import RegScript.Nano.Bank.Overwrite

namespace RegScript.NanoBase.WalkBank
open OperandFrame ReleaseMachine

theorem fitInserted (bs cs id : Nat) (st : State) (v : Bank) (has : st.banks[id]?=some v)
    (fit : StoreFrame.fits bs cs st) (x : Bytes) (width : x.length≤520) :
    StoreFrame.fits bs cs (inserted id v x st) := by
  simp only [StoreFrame.fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at fit ⊢
  obtain ⟨ix,eq⟩ := List.getElem?_eq_some_iff.mp has
  have seen : v∈st.banks := eq ▸ List.getElem_mem ix
  have valid := fit.2 v seen
  simp only [StoreFrame.validBank,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at valid
  refine ⟨⟨by simpa [inserted] using fit.1.1,fit.1.2⟩,?_⟩
  intro b installed
  rcases List.mem_or_eq_of_mem_set installed with keep|rfl
  · exact fit.2 b keep
  · change StoreFrame.validBank cs {v with values:=nextValues v x}=true
    simp only [StoreFrame.validBank,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,nextValues]
    split
    · next space =>
      simp only [decide_eq_true_eq]
      refine ⟨⟨by simp;omega,valid.1.2⟩,?_⟩
      intro w present
      rcases List.mem_append.mp present with old|new
      · exact valid.2 w old
      · exact (List.mem_singleton.mp new) ▸ width
    · next full =>
      simp only [decide_eq_true_eq]
      refine ⟨⟨by simp;omega,valid.1.2⟩,?_⟩
      intro w present
      rcases List.mem_append.mp present with old|new
      · exact valid.2 w (List.mem_of_mem_drop old)
      · exact (List.mem_singleton.mp new) ▸ width

theorem rows_apart (state : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (dst : Fin 15) (n : Nat) :
    (state.inside ((StoreFrame.store bs cs).register dst)::rows state (StoreFrame.bank id cs) n).Pairwise before := by
  let b := StoreFrame.bank id cs
  let slots := fun i => state.inside (b.slots i)
  have pair : ((List.finRange cs).map slots).Pairwise before :=
    List.pairwise_map.mpr ((List.nodup_finRange cs).imp fun {i j} ne => embedding_before state _ _ (StoreFrame.slots_before id i j ne))
  apply List.pairwise_cons.mpr
  constructor
  · intro row member
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    exact embedding_before state _ _ (StoreFrame.register_slot_before dst id i)
  · exact pair.sublist ((List.take_sublist n (List.finRange cs)).map slots)

private theorem selectPush (st : Layout (StoreFrame.size bs cs) m) (bytes : UlebSelect.BytePins m) (fee : Nat → Body m)
    (b : BankRegion (StoreFrame.size bs cs) cs) (reg : Layout Width m) (pc w n : Nat) (short overwrite : Bool) :
    operation st bytes fee b reg (if overwrite then 1 else 2) pc w n short=push st b reg n overwrite fee := by
  cases overwrite <;> rfl

theorem pushPlan (state : Layout (StoreFrame.size bs cs) m) (bytes : UlebSelect.BytePins m) (fee : Nat → Body m)
    (id : Fin bs) (dst : Fin 15) (pc w : Nat) (short overwrite : Bool) (f : Frame m) (st : State) (v : Bank)
    (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st) (has : st.banks[id.val]?=some v) :
    let reg := state.inside ((StoreFrame.store bs cs).register dst)
    let x := st.registers dst
    let used := min (v.values.length+1) v.shape.capacity
    let b := StoreFrame.bank id cs
    ControlBranch.eval (use state bytes fee reg (if overwrite then 1 else 2) pc w short id.val) f=
      if v.shape.accepts x && (overwrite || v.values.length<v.shape.capacity) then
        (run (fee (VM.units x.length)) f).bind (placed (state.inside b.count) reg (rows state b used) used)
      else none := by
  intro reg x used b
  have val : valueOf reg f=x := rep.reg dst
  have alloc := rep.room id v has
  rw [use_installed state bytes fee reg _ pc w short id f st v rep has,selectPush,
    pushPaid state b reg v.values.length v.shape overwrite fee f (rep.capacity id v has) (rep.width id v has)
      (rep.variableWidth id v has) alloc.2 alloc.1 (rows_apart state id dst _),val]

theorem pushFrom (state : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (r : Layout Width m)
    (f : Frame m) (st : State) (v : Bank) (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st)
    (has : st.banks[id.val]?=some v) (offRows : ∀ j,before r (state.inside ((StoreFrame.bank id cs).slots j))) :
    let b := StoreFrame.bank id cs
    let used := min (v.values.length+1) v.shape.capacity
    ∃ g, placed (state.inside b.count) r (rows state b used) used f=some g ∧
      StoreHolds (StoreFrame.store bs cs) (state.get g) (inserted id.val v (valueOf r f) st) ∧
      ∀ j,StoreFrame.unrelated ((StoreFrame.store bs cs).embed state) id j → g j=f j := by
  intro b used
  have apart : (r::rows state b used).Pairwise before := by
    apply List.pairwise_cons.mpr
    refine ⟨?_,(List.pairwise_cons.mp (rows_apart state id 0 used)).2⟩
    intro row member
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
    exact offRows j
  have room := rep.room id v has
  have bounded : used≤cs := Nat.le_trans (Nat.min_le_right ..) room.2.2.1
  have width := row_count state b used bounded
  have nonempty : rows state b used≠[] := by
    intro empty;rw [empty] at width
    change 0=min _ _ at width
    omega
  have off (p : Layout Width m) (h : p∈rows state b used) : before p (state.inside b.count) := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact embedding_before state _ _ (StoreFrame.slot_count_off id id i)
  obtain ⟨g,ok,ins⟩ := placed_eq r (state.inside b.count) _ used f nonempty apart off
  refine ⟨g,ok,?_,fun j clear => keep_pin state b r used f g ins j clear.2.1 (fun i _ => clear.2.2 i)⟩
  by_cases short : v.values.length<v.shape.capacity
  · have inc : used=v.values.length+1 := Nat.min_eq_left short
    rw [inc] at ins
    simpa only [inserted,nextValues,if_pos short] using StoreFrame.after_push state id r f g st v rep has short ins
  · have full : v.values.length=v.shape.capacity := by omega
    have same : used=v.values.length := by dsimp [used];omega
    rw [same] at ins
    simpa only [inserted,nextValues,if_neg short] using StoreFrame.after_overwrite state id r f g st v rep has full ins

theorem push_effect (state : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (dst : Fin 15)
    (f : Frame m) (st : State) (v : Bank) (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st)
    (has : st.banks[id.val]?=some v) :
    let r := state.inside ((StoreFrame.store bs cs).register dst)
    let b := StoreFrame.bank id cs
    let used := min (v.values.length+1) v.shape.capacity
    ∃ g, placed (state.inside b.count) r (rows state b used) used f=some g ∧
      StoreHolds (StoreFrame.store bs cs) (state.get g) (inserted id.val v (st.registers dst) st) ∧
      ∀ j,StoreFrame.unrelated ((StoreFrame.store bs cs).embed state) id j → g j=f j := by
  intro r b used
  have val : valueOf r f=st.registers dst := rep.reg dst
  rw [←val]
  exact pushFrom state id r f st v rep has (fun j => embedding_before state _ _ (StoreFrame.register_slot_before dst id j))

end RegScript.NanoBase.WalkBank
