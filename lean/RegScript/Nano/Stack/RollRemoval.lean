import RegScript.Nano.Stack.RollRows

namespace RegScript.NanoBase.WalkBank
open OperandFrame ControlBranch

def takeRows (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (n : Nat) (age : Fin cs) :=
  let head := state.inside (b.slots age)
  (removeYoung head (suffix state b n (age.val+1))).seq (setWord (state.inside b.count) (n-1))

theorem takeRows_eq (state : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (n : Nat) (age : Fin cs)
    (inside : age.val<n) (bound : n≤cs) (short : n-1<2^64) (f : Frame m) :
    let b := StoreFrame.bank id cs
    ∃ g,run (takeRows state b n age) f=some g ∧ StoreFrame.Taken state id n age.val f g ∧
      ∀ j,StoreFrame.unrelated ((StoreFrame.store bs cs).embed state) id j → g j=f j := by
  intro b
  let rs := suffix state b n age.val
  let head := state.inside (b.slots age)
  let tail := suffix state b n (age.val+1)
  have size : rs.length=n-age.val := by simp [rs,suffix,liveAges,Nat.min_eq_left bound]
  have ne : rs≠[] := by intro empty;rw [empty] at size;change 0=n-age.val at size;omega
  have head_ : rs.head ne=head := by rw [List.head_eq_getElem];simp [rs,suffix,head]
  have tail_ : rs.tail=tail := by simp [rs,suffix,tail,←List.drop_one,List.drop_drop]
  have same : head::tail=rs := by rw [←head_,←tail_];exact List.cons_head_tail ne
  have sub : rs.Sublist (rows state b n) := (List.drop_sublist age.val (liveAges cs n)).map _
  have apart := (List.pairwise_cons.mp (rows_apart state id 0 n)).2.sublist sub
  have off (r : Layout Width m) (mem : r∈rs) : before r (state.inside b.count) := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact embedding_before state _ _ (StoreFrame.slot_count_off id id j)
  have lastAt : head::tail=rs.dropLast++[rs.getLast ne] := same.trans (List.dropLast_concat_getLast ne).symm
  obtain ⟨g,ran,clean⟩ := retire head (rs.getLast ne) tail rs.dropLast (state.inside b.count) n false f lastAt
    (same ▸ apart) (same ▸ off)
  rw [same] at clean
  refine ⟨g,ran,takenAges state id n age.val f g inside bound short clean,?_⟩
  intro j outside
  apply clean.outside j outside.2.1
  intro r found
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp found
  exact outside.2.2 k

end RegScript.NanoBase.WalkBank
