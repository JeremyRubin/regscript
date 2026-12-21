import RegScript.Nano.Storage.TakenStore
import RegScript.Nano.Storage.EndRemoval

namespace RegScript.NanoBase.WalkBank
open OperandFrame ControlBranch

def suffix (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs) (n age : Nat) :=
  ((liveAges cs n).drop age).map (fun i => state.inside (b.slots i))

private theorem spanWidth (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (n age : Nat) (bound : n≤cs) : (suffix state b n age).length=n-age := by
  simp [suffix,liveAges,Nat.min_eq_left bound]

private theorem member (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (n age : Nat) (r : Layout Width m) (found : r∈suffix state b n age) :
    ∃ j : Fin cs,age≤j.val ∧ j.val<n ∧ r=state.inside (b.slots j) := by
  obtain ⟨j,mem,rfl⟩ := List.mem_map.mp found
  obtain ⟨k,within,eq⟩ := List.mem_iff_getElem.mp mem
  have num := congrArg Fin.val eq
  simp [liveAges,List.getElem_drop,List.getElem_take,List.getElem_finRange] at num within
  exact ⟨j,by omega,by omega,rfl⟩

private theorem atSlot (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (n age j : Nat) (bound : n≤cs) (inside : age+j<n) (f : Frame m) :
    (rowsAt (suffix state b n age) f)[j]?=some ((state.inside (b.slots ⟨age+j,by omega⟩)).get f) := by
  rw [List.getElem?_eq_getElem (by simp [rowsAt,spanWidth _ _ _ _ bound];omega)]
  simp [rowsAt,suffix]

theorem takenAges (state : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (n age : Nat)
    (f g : Frame m) (chosen : age<n) (bound : n≤cs) (short : n-1<2^64)
    (clean : Retired (state.inside (StoreFrame.bank id cs).count) (suffix state (StoreFrame.bank id cs) n age) n false f g) :
    StoreFrame.Taken state id n age f g := by
  let b := StoreFrame.bank id cs
  let rs := suffix state b n age
  have size (v : Frame m) : (rowsAt rs v).length=n-age := by simp [rowsAt,rs,spanWidth _ _ _ _ bound]
  have keep (j : Fin m) (free : (state.inside b.count).localPin j=none)
      (off : ∀ i : Fin cs,age≤i.val → i.val<n → (state.inside (b.slots i)).localPin j=none) : g j=f j := by
    apply clean.outside j free
    intro r found
    obtain ⟨p,lo,hi,rfl⟩ := member state b n age r found
    exact off p lo hi
  refine ⟨StoreFrame.mutation_view state id n f g (fun j ct no => keep (state.pin j)
    (by simp [Layout.inside,state.read_pin,b,ct]) (fun i _ hi => by simp [Layout.inside,state.read_pin,b,no i hi])),
    number_of _ _ _ short (fun i => congrFun clean.length i),?_,?_⟩
  · intro i inside _
    by_cases younger : i.val<age
    · rw [if_pos younger]
      funext j
      let p := state.inside (b.slots i)
      apply keep (p.pin j) (embedding_before state _ _ (StoreFrame.slot_count_off id id i) j)
      intro k lo _
      exact embedding_before state _ _ (StoreFrame.slots_before id i k (fun eq => by cases eq;omega)) j
    · rw [if_neg younger]
      let at_ := i.val-age
      have one := congrArg (fun xs : List (Frame Width) => xs[at_]?) clean.rows
      simp only [Bool.false_eq_true,if_false] at one
      rw [atSlot state b n age at_ bound (by dsimp [at_];omega) g,List.getElem?_append_left (by rw [List.length_drop,size f];dsimp [at_];omega),
        List.getElem?_drop,atSlot state b n age (1+at_) bound (by dsimp [at_];omega) f] at one
      have left : age+at_=i.val := by dsimp [at_];omega
      have right : age+(1+at_)=i.val+1 := by omega
      simpa only [left,right,Layout.inside_get,b] using Option.some.inj one
  · intro i last
    let k := i.val-age
    have one := congrArg (fun xs : List (Frame Width) => xs[k]?) clean.rows
    simp only [Bool.false_eq_true,if_false] at one
    rw [atSlot state b n age k bound (by dsimp [k];omega) g,List.getElem?_append_right (by rw [List.length_drop,size f];dsimp [k];omega),
      List.length_drop,size f,show k-(n-age-1)=0 by dsimp [k];omega] at one
    have at_ : age+k=i.val := by dsimp [k];omega
    change (state.inside (b.slots i)).get g live=false
    simpa only [at_] using congrFun (Option.some.inj one) live

end RegScript.NanoBase.WalkBank
