import RegScript.Nano.Bank.Retire

namespace RegScript.NanoBase.WalkBank
open OperandFrame

private theorem viewAt (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (f : Frame m) (n j : Nat) (bound : n≤cs) (in_ : j<n) :
    (rowsAt (rows state b n) f)[j]?=some ((state.inside (b.slots ⟨j,by omega⟩)).get f) := by
  rw [List.getElem?_eq_getElem (by simp [rowsAt,row_count state b n bound,in_])]
  simp [rowsAt,rows]

theorem removedAges (state : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (n : Nat) (oldest : Bool)
    (f g : Frame m) (pos : 0<n) (bound : n≤cs) (short : n-1<2^64)
    (clean : Retired (state.inside (StoreFrame.bank id cs).count) (rows state (StoreFrame.bank id cs) n) n oldest f g) :
    StoreFrame.Removal state id n oldest f g := by
  let b := StoreFrame.bank id cs
  let rs := rows state b n
  have size (v : Frame m) : (rowsAt rs v).length=n := by simp [rowsAt,rs,row_count state b n bound]
  have keep (j : Fin m) (free : (state.inside b.count).localPin j=none)
      (off : ∀ i : Fin cs,i.val<n → (state.inside (b.slots i)).localPin j=none) : g j=f j := by
    apply clean.outside j free
    intro r member
    obtain ⟨i,yes,rfl⟩ := List.mem_map.mp member
    obtain ⟨k,within,eq⟩ := List.mem_iff_getElem.mp yes
    simp [liveAges,List.getElem_take,List.getElem_finRange] at eq
    have num : k=i.val := by simpa using congrArg Fin.val eq
    simp [liveAges] at within
    apply off;omega
  refine ⟨StoreFrame.mutation_view state id n f g (fun j ct no => keep (state.pin j)
    (by simp [Layout.inside,state.read_pin,b,ct]) (fun i hi => by simp [Layout.inside,state.read_pin,b,no i hi])),
    number_of _ _ _ short (fun i => congrFun clean.length i),?_,?_⟩
  · intro i within _
    have at_ := congrArg (fun xs : List (Frame Width) => xs[i.val]?) clean.rows
    have left := viewAt state b g n i.val bound (by omega)
    rw [left] at at_
    cases dir : oldest
    · simp only [dir,Bool.false_eq_true,if_false] at at_
      rw [List.getElem?_append_left (by rw [List.length_drop,size f];omega),List.getElem?_drop,
        viewAt state b f n (1+i.val) bound (by omega)] at at_
      simpa [Nat.add_comm] using Option.some.inj at_
    · simp only [dir,if_true] at at_
      rw [List.getElem?_append_left (by rw [List.length_dropLast,size f];omega),List.getElem?_dropLast,
        if_pos (by rw [size f];omega),viewAt state b f n i.val bound (by omega)] at at_
      exact Option.some.inj at_
  · intro i last
    have at_ := congrArg (fun xs : List (Frame Width) => xs[i.val]?) clean.rows
    rw [viewAt state b g n i.val bound (by omega)] at at_
    have remaining : (if oldest then (rowsAt rs f).dropLast else (rowsAt rs f).drop 1).length=n-1 := by
      cases oldest <;> simp [size]
    rw [List.getElem?_append_right (by rw [remaining];omega),remaining,show i.val-(n-1)=0 by omega] at at_
    exact congrFun (Option.some.inj at_) live

end RegScript.NanoBase.WalkBank
