import RegScript.Nano.Stack.RetiredAges
import RegScript.Nano.Bank.PushEffect

namespace RegScript.NanoBase.WalkBank
open OperandFrame ControlBranch

def endRows (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (n : Nat) (ok : 0<n ∧ n≤cs) (oldest : Bool) :=
  let last := state.inside (b.slots ⟨n-1,by omega⟩)
  let head := state.inside (b.slots ⟨0,by omega⟩)
  let tail := ((liveAges cs n).drop 1).map (fun i => state.inside (b.slots i))
  let update := if oldest then last.link (Product.constant (fun _ => false)) else removeYoung head tail
  update.seq (setWord (state.inside b.count) (n-1))

theorem endRows_eq (state : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (n : Nat) (ok : 0<n ∧ n≤cs)
    (oldest : Bool) (f : Frame m) (short : n-1<2^64) :
    let b := StoreFrame.bank id cs
    ∃ g,run (endRows state b n ok oldest) f=some g ∧ StoreFrame.Removal state id n oldest f g ∧
      ∀ j,StoreFrame.unrelated ((StoreFrame.store bs cs).embed state) id j → g j=f j := by
  intro b
  let rs := rows state b n
  let last := state.inside (b.slots ⟨n-1,by omega⟩)
  let head := state.inside (b.slots ⟨0,by omega⟩)
  let tail := ((liveAges cs n).drop 1).map (fun i => state.inside (b.slots i))
  have size : rs.length=n := row_count state b n ok.2
  have ne : rs≠[] := fun bad => by rw [bad] at size;change 0=n at size;omega
  have head_ : rs.head ne=head := by rw [List.head_eq_getElem];simp [head,rs,rows]
  have tail_ : rs.tail=tail := by simp [tail,rs,rows,←List.drop_one]
  have same : head::tail=rs := by rw [←head_,←tail_];exact List.cons_head_tail ne
  have last_ : rs.getLast ne=last := by
    rw [List.getLast_eq_getElem]
    simp [rs,rows,last,Nat.min_eq_left ok.2]
  have lastAt : head::tail=rs.dropLast++[last] := by rw [same,←last_];exact (List.dropLast_concat_getLast ne).symm
  have apart := (List.pairwise_cons.mp (rows_apart state id 0 n)).2
  have off (r : Layout Width m) (mem : r∈rs) : before r (state.inside b.count) := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact embedding_before state _ _ (StoreFrame.slot_count_off id id j)
  obtain ⟨g,ran,h⟩ := retire head last tail rs.dropLast (state.inside b.count) n oldest f lastAt (same ▸ apart)
    (same ▸ off)
  rw [same] at h
  refine ⟨g,ran,removedAges state id n oldest f g ok.1 ok.2 short h,?_⟩
  intro j away
  apply h.outside j away.2.1
  intro r mem
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
  exact away.2.2 a

end RegScript.NanoBase.WalkBank
