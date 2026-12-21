import RegScript.Nano.Stack.PushedRows

namespace RegScript.NanoBase.WalkBank
open OperandFrame

private theorem at_ (a b : List α) (eqn : a=b) (k : Nat) (ka : k<a.length) (kb : k<b.length) : a[k]=b[k] := by
  subst b; rfl

theorem row_count (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (used : Nat) (bound : used≤cs) : (rows state b used).length=used := by simp [rows,Nat.min_eq_left bound]

private theorem age (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (used k : Nat) (bound : used≤cs) (within : k<used) :
    (rows state b used)[k]'(by rw [row_count _ _ _ bound]; exact within)=state.inside (b.slots ⟨k,by omega⟩) := by
  simp [rows]

theorem newest (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (src : Layout Width m) (used : Nat) (bound : used≤cs) (positive : 0<used) (f g : Frame m)
    (installed : Insertion src (state.inside b.count) (rows state b used) used f g) :
    (state.inside (b.slots ⟨0,by omega⟩)).get g=occupiedRow (src.get f) := by
  let rs := rows state b used
  have len : rs.length=used := row_count state b used bound
  have eq := at_ _ _ installed.contents 0 (by simp [rowsAt,len,rs,positive]) (by simp)
  simp only [rowsAt,List.getElem_map,List.getElem_cons_zero] at eq
  rw [age _ _ _ _ bound positive] at eq; exact eq

theorem older (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (src : Layout Width m) (used j : Nat) (bound : used≤cs) (within : j+1<used) (f g : Frame m)
    (installed : Insertion src (state.inside b.count) (rows state b used) used f g) :
    (state.inside (b.slots ⟨j+1,by omega⟩)).get g=(state.inside (b.slots ⟨j,by omega⟩)).get f := by
  have len := row_count state b used bound
  have eq := at_ _ _ installed.contents (j+1) (by simp [rowsAt,len,within]) (by simp [rowsAt,len]; omega)
  simp only [rowsAt,List.getElem_cons_succ,List.getElem_map,List.getElem_take] at eq
  rw [age _ _ _ _ bound within,age _ _ _ _ bound (by omega)] at eq; exact eq

theorem keep_pin (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (src : Layout Width m) (used : Nat) (f g : Frame m) (ins : Insertion src (state.inside b.count) (rows state b used) used f g)
    (j : Fin m) (out : (state.inside b.count).localPin j=none)
    (away : ∀ i:Fin cs,i.val<used → (state.inside (b.slots i)).localPin j=none) : g j=f j := by
  apply ins.outside j out
  intro r mem
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp mem
  apply away
  obtain ⟨k,hk,val⟩ := List.mem_iff_getElem.mp h
  simp [List.getElem_take,List.getElem_finRange] at val
  have same : k=i.val := by simpa using congrArg Fin.val val
  simp at hk; omega

end RegScript.NanoBase.WalkBank
