import RegScript.Nano.Walk.Segments
import RegScript.Nano.Stack.RollRows

namespace RegScript.NanoBase.WalkSegments
open OperandFrame ControlBranch CandidateProbe

private def row (st : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (i : Fin cs) := st.inside ((StoreFrame.bank id cs).slots i)
private def count (st : Layout (StoreFrame.size bs cs) m) (id : Fin bs) := st.inside (StoreFrame.bank id cs).count

private def moved (st : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (n remove : Nat) (bound : n≤cs)
    (i : Nat) (f : Frame m) : Frame Width :=
  if h : i+remove<n then (row st id ⟨i+remove,by omega⟩).get f else fun _ => false

private theorem one (st : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (n remove i : Nat) (pos : 0<remove)
    (inside : i<n) (bound : n≤cs) (tail : Body m) (f : Frame m) :
    let dst := row st id ⟨i,by omega⟩
    run (trimSlot st (StoreFrame.bank id cs) n remove i tail) f=run tail (dst.put f (moved st id n remove bound i f)) := by
  dsimp only
  rw [trimSlot,dif_pos (by omega)]
  by_cases hit : i+remove<n
  · rw [dif_pos ⟨hit,by omega⟩,run,WalkBank.copy,Layout.load_all]
    · simp only [moved,dif_pos hit,Option.bind_some,Source.read,row]
    · exact embedding_before st _ _ (StoreFrame.slots_before id _ _ (fun h => by have := congrArg Fin.val h;dsimp at this;omega))
  · rw [dif_neg (by omega),run,Layout.link_eq,Product.constant_eq]
    simp only [moved,dif_neg hit,Option.map_some,Option.bind_some,row]

private structure Shifted (st : Layout (StoreFrame.size bs cs) m) (id : Fin bs)
    (n remove : Nat) (bound : n≤cs) (todo : List Nat) (f g : Frame m) : Prop where
  size : (count st id).get g=fun i => (n-remove).testBit i.val
  slot : ∀ i : Fin cs,i.val∈todo → (row st id i).get g=moved st id n remove bound i.val f
  other : ∀ j,(count st id).localPin j=none → (∀ i : Fin cs,i.val∈todo → (row st id i).localPin j=none) → g j=f j

private theorem runSlots (st : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (n remove : Nat) (pos : 0<remove)
    (bound : n≤cs) (todo : List Nat) (asc : todo.Pairwise (·<·)) (small : ∀ i∈todo,i<n) (f : Frame m) :
    ∃ g,run (todo.foldr (trimSlot st (StoreFrame.bank id cs) n remove) (WalkBank.setWord (count st id) (n-remove))) f=some g ∧
      Shifted st id n remove bound todo f g := by
  induction todo generalizing f with
  | nil =>
    let len := count st id
    let g := len.put f fun i => (n-remove).testBit i.val
    refine ⟨g,?_,?_⟩
    · simp [WalkBank.setWord,Layout.link_eq,Product.constant_eq,g,len]
    · refine ⟨Layout.get_put ..,?_,?_⟩
      · intro _ h;cases h
      · intro j h _;simp [g,len,Layout.put,h]
  | cons a rest ih =>
    have inside := small a (.head _)
    let i : Fin cs := ⟨a,by omega⟩
    let dst := row st id i
    let g := dst.put f (moved st id n remove bound a f)
    obtain ⟨later,sorted⟩ := List.pairwise_cons.mp asc
    obtain ⟨z,ran,changed⟩ := ih sorted (fun k h => small _ (.tail _ h)) g
    refine ⟨z,?_,changed.size,?_,?_⟩
    · rw [List.foldr_cons,one st id n remove a pos inside bound];exact ran
    · intro ix mem
      rcases List.mem_cons.mp mem with here|suffix
      · have agree : ix=i := Fin.ext here
        subst ix
        have same : dst.get z=dst.get g := funext fun j => changed.other _ (embedding_before st _ _ (StoreFrame.slot_count_off id id i) j)
          (fun k member => embedding_before st _ _ (StoreFrame.slots_before id i k (fun h => by have := later k.val member;cases h;omega)) j)
        exact same.trans (Layout.get_put ..)
      · rw [changed.slot ix suffix]
        have greater := later ix.val suffix
        unfold moved
        split
        · rename_i hit
          have neq : (⟨ix.val+remove,by omega⟩ : Fin cs)≠i := fun eq => by have := congrArg Fin.val eq;dsimp [i] at this;omega
          funext j
          have dis := embedding_before st _ _ (StoreFrame.slots_before id _ _ neq) j
          change (dst.put f _) ((row st id _).pin j)=f ((row st id _).pin j)
          change dst.localPin ((row st id _).pin j)=none at dis
          simp only [Layout.put,dis]
        · rfl
    · intro j off other
      rw [changed.other j off (fun k hk => other k (.tail _ hk))]
      have free := other i (.head _)
      simp [g,dst,Layout.put,free]

theorem trim_eq (st : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (n remove : Nat)
    (pos : 0<remove) (bound : n≤cs) (fits : n-remove<2^64) (f : Frame m) :
    let b := StoreFrame.bank id cs
    ∃ g,run (trim st b n remove) f=some g ∧ StoreFrame.PushView st id n f g ∧ number (st.get g) b.count.pin=n-remove ∧
      (∀ i : Fin cs,i.val<n → (st.inside (b.slots i)).get g=
        if h : i.val+remove<n then (st.inside (b.slots ⟨i.val+remove,by omega⟩)).get f else fun _ => false) ∧
      ∀ j,StoreFrame.unrelated ((StoreFrame.store bs cs).embed st) id j → g j=f j := by
  dsimp only
  obtain ⟨g,ran,change_⟩ := runSlots st id n remove pos bound (List.range n)
    List.pairwise_lt_range (fun _ h => List.mem_range.mp h) f
  refine ⟨g,ran,?_,number_of _ _ _ fits (congrFun change_.size),fun i h => change_.slot i (List.mem_range.mpr h),?_⟩
  · apply StoreFrame.mutation_view
    intro j off rows_
    exact change_.other (st.pin j) (by simp [count,Layout.inside,st.read_pin,off])
      (fun i hi => by simp [row,Layout.inside,st.read_pin,rows_ i (List.mem_range.mp hi)])
  · intro j free
    exact change_.other j free.2.1 (fun i _ => free.2.2 i)

end RegScript.NanoBase.WalkSegments
