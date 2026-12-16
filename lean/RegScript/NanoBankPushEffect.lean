import RegScript.NanoBankPushSource
import RegScript.NanoBankOverwrite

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
  obtain ⟨g,ok,ins⟩ := placed_eq r (state.inside b.count) _ used f nonempty (rows_apart state id dst used) off
  refine ⟨g,ok,?_,fun j clear => keep_pin state b r used f g ins j clear.2.1 (fun i _ => clear.2.2 i)⟩
  rw [←val]
  by_cases short : v.values.length<v.shape.capacity
  · have inc : used=v.values.length+1 := Nat.min_eq_left short
    rw [inc] at ins
    simpa only [inserted,nextValues,if_pos short] using StoreFrame.after_push state id r f g st v rep has short ins
  · have full : v.values.length=v.shape.capacity := by omega
    have same : used=v.values.length := by dsimp [used];omega
    rw [same] at ins
    simpa only [inserted,nextValues,if_neg short] using StoreFrame.after_overwrite state id r f g st v rep has full ins

end RegScript.NanoBase.WalkBank
