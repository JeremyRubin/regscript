import RegScript.Nano.Walk.Batch

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkBatch
open ControlBranch

/-- Each caller bit selects the literal written after a successful
return. Both alternatives share the same callee body. -/
private def save (pins : List (Fin m)) (callee : Body m) : Body m :=
  pins.foldr (fun i next => .branch i (.seq next (.literal i true)) (.seq next (.literal i false))) callee

private def restore (pins : List (Fin m)) (f g : Frame m) : Frame m :=
  fun j => if j∈pins then f j else g j

private theorem save_eq (pins : List (Fin m)) (callee : Body m) (f : Frame m) :
    run (save pins callee) f=(run callee f).map (restore pins f) := by
  induction pins with
  | nil => cases ran : run callee f <;> simp [save,ran];rfl
  | cons i pins ih =>
    change run (.branch i (.seq (save pins callee) (.literal i true))
      (.seq (save pins callee) (.literal i false))) f=_
    cases b : f i <;> simp only [run,b,Bool.false_eq_true,if_false,if_true,ih] <;>
      cases executed : run callee f <;> simp only [Option.map_none,Option.bind_none,Option.map_some,Option.bind_some] <;>
      apply congrArg some <;> funext j <;> by_cases same : j=i <;> simp_all [restore]

private theorem pins_eq (slot : Layout n m) (f g : Frame m) :
    restore ((List.finRange n).map slot.pin) f g=slot.put g (slot.get f) := by
  funext j
  cases which : slot.localPin j with
  | none =>
    have outside : j∉(List.finRange n).map slot.pin := by
      rintro member
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
      rw [slot.read_pin] at which;contradiction
    simp [restore,Layout.put,which,outside]
  | some i =>
    obtain rfl := slot.pin_read j i which
    have inside : slot.pin i∈(List.finRange n).map slot.pin := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
    simp [restore,Layout.put,Layout.get,which,inside]

/-- The program cursor, argument index, routine and visit, followed by
the bank-age cursor file. The signed arithmetic workspace follows it. -/
abbrev controls (p : Ports n m bs cs) :=
  p.scratch.inside (Product.left (56+255*32) (64+(33+BatchAge.width)))

private def scope (slot : Layout d m) (callee : Plan m) : Plan m :=
  .checked ⟨fun _ => save ((List.finRange d).map slot.pin) (lower callee),
    fun f => (eval callee f).map (fun g => slot.put g (slot.get f)),fun f => by
      rw [save_eq,correct];congr 1;funext g;exact pins_eq slot f g,none,by simp⟩

def scopedCall (p : Ports n m bs cs) (call : Nat → Layout 8 m → Plan m) (id : Nat) (ord : Layout 8 m) : Plan m :=
  scope (controls p) (call id ord)

theorem scopedCall_eq (p : Ports n m bs cs) (call : Nat → Layout 8 m → Plan m) (id : Nat) (ord : Layout 8 m) (f : Frame m) :
    eval (scopedCall p call id ord) f=(eval (call id ord) f).map (fun g => (controls p).put g ((controls p).get f)) := rfl

end RegScript.NanoBase.WalkBatch
