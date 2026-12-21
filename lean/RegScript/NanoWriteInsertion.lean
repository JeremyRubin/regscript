import RegScript.Nano.Stack.PushedRows

namespace RegScript.NanoBase.OperandFrame
open WalkBank

/-- An ordinary destination already receives an occupied output row.
Its unstamped physical shift is the same bank insertion as BWRITE. -/
theorem written_insertion (w : WriteInputs m cs) (f : Frame m) (c : Nat)
    (space : c<cs) (apart : WriteApart w) (present : w.value.get f live=true) :
    Insertion w.value w.count (firstSlots w c) (c+1) f (written w f (.stack c)) := by
  let rs := firstSlots w c
  have len : rs.length=c+1 := by simp [rs,firstSlots];omega
  have sub : (w.value::rs).Sublist (w.value::(List.finRange cs).map w.slots) := List.Sublist.cons_cons _ (List.take_sublist ..)
  have shift := shifted_rows w.value rs f (apart.slots.sublist sub)
  have stamped : occupiedRow (w.value.get f)=w.value.get f := by
    funext i;by_cases h : i=live
    · subst i;simp [occupiedRow,present]
    · simp [occupiedRow,h]
  have copies : rowsAt rs (written w f (.stack c))=rowsAt rs (shifted w.value rs f) := by
    apply List.map_congr_left
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hr)
    funext j; simp [written,Layout.get,Layout.put,before_symm _ _ (apart.countSlot i) j,rs]
  refine ⟨Layout.get_put ..,?_,?_⟩
  · change rowsAt rs _=occupiedRow _::rowsAt (rs.take (rs.length-1)) f
    rw [copies,shift,len,List.take_succ_cons,stamped]
    rfl
  · intro j count slots
    simp only [written,Layout.put,count]
    exact shifted_other _ _ _ _ slots

end RegScript.NanoBase.OperandFrame
