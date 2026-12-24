import RegScript.Nano.Storage.StoreFrame
import RegScript.Nano.Control.ControlBranch
import RegScript.ReleaseBankOps

namespace RegScript.NanoBase.WalkBank
open OperandFrame CandidateProbe ControlBranch ReleaseMachine

private def next (selector previous argument : Nat) : Int :=
  if selector%2=1 then ReleaseBatch.nextAge previous argument else argument

/-- A successful cursor move stores its new age before handing the same
age to the access. The bank operation checks the live count, so a failed
access does not publish either a cursor or a value. -/
def cursor (state : Layout (StoreFrame.size bs cs) m) (selector argument : Nat)
    (k : Nat → Plan m) : Plan m :=
  if h : (selector-1)/2<255 then
    let age := StoreFrame.cursorAge state ⟨(selector-1)/2,h⟩
    .word age.pin (2^32-1) fun old =>
      let n := next selector old argument
      if 0≤n ∧ n<2^32 then
        .seq (.action (age.link (Product.constant (fun i => n.toNat.testBit i.val)))) (k n.toNat)
      else .action .reject
  else .action .reject

def moved (state : Layout (StoreFrame.size bs cs) m) (selector n : Nat) (f : Frame m) :=
  if h : (selector-1)/2<255 then
    (StoreFrame.cursorAge state ⟨(selector-1)/2,h⟩).put f (fun i => n.testBit i.val)
  else f

private theorem liftState (x : Option α) (st : State) :
    (liftM x : Op α) st=x.map (fun v => (v,st)) := by cases x <;> rfl

private theorem move_eq (selector argument old : Nat) (st : State)
    (read : st.ages[(selector-1)/2]?=some old) :
    moveCursor selector argument st =
      let n := next selector old argument
      if 0≤n ∧ n<2^32 then some (n.toNat,{st with ages:=st.ages.set ((selector-1)/2) n.toNat}) else none := by
  simp only [moveCursor,bind,StateT.bind,show (get : Op State) st = some (st,st) from rfl,
    Option.bind_some,liftState,read,Option.map_some,guard,next]
  split <;> split <;> rfl

theorem cursor_eq (state : Layout (StoreFrame.size bs cs) m) (selector argument : Nat)
    (k : Nat → Plan m) (f : Frame m) (st : State)
    (rep : StoreFrame.Ages bs cs (state.get f) st.ages) (bound : (selector-1)/2<st.ages.length) :
    eval (cursor state selector argument k) f =
      (moveCursor selector argument st).bind fun (n,_) => eval (k n) (moved state selector n f) := by
  have room := Nat.lt_of_lt_of_le bound rep.room
  let slot : Fin 255 := ⟨(selector-1)/2,room⟩
  let old := st.ages[(selector-1)/2]
  let age := StoreFrame.cursorAge state slot
  have read : st.ages[(selector-1)/2]?=some old := List.getElem?_eq_getElem bound
  have value : number f age.pin=old := rep.slot slot old read
  have small : old < 2^32 := value ▸ (bits (age.get f)).isLt
  rw [cursor,dif_pos room,move_eq _ _ _ _ read]
  change (if number f age.pin ≤ 2^32-1 then _ else _) = _
  rw [value,if_pos (by omega)]
  dsimp only
  unfold number age slot at value
  rw [value]
  split
  · simp only [eval,Layout.link_eq,Product.constant_eq,moved,dif_pos room,Option.map_some,Option.bind_some]
  · rfl

theorem move_result {selector argument n : Nat} {st out : State}
    (ok : moveCursor selector argument st=some (n,out)) :
    n<2^32 ∧ out={st with ages:=st.ages.set ((selector-1)/2) n} := by
  cases read : st.ages[(selector-1)/2]? with
  | none =>
    simp only [moveCursor,bind,StateT.bind,show (get : Op State) st = some (st,st) from rfl,
      Option.bind_some,liftState,read,Option.map_none,Option.bind_none] at ok
    contradiction
  | some old =>
    rw [move_eq _ _ _ _ read] at ok
    dsimp only at ok
    split at ok
    · cases ok; exact ⟨by omega,rfl⟩
    · contradiction

theorem moved_ages (state : Layout (StoreFrame.size bs cs) m) (selector argument n : Nat)
    (f : Frame m) (st out : State) (rep : StoreFrame.Ages bs cs (state.get f) st.ages)
    (bound : (selector-1)/2<st.ages.length) (ok : moveCursor selector argument st=some (n,out)) :
    StoreFrame.Ages bs cs (state.get (moved state selector n f)) out.ages := by
  obtain ⟨fit,rfl⟩ := move_result ok
  have room := Nat.lt_of_lt_of_le bound rep.room
  let slot : Fin 255 := ⟨(selector-1)/2,room⟩
  rw [moved,dif_pos room,StoreFrame.cursorAge,Layout.inside_put,Layout.get_put]
  refine ⟨by simpa using rep.room,?_⟩
  intro j v hit
  change (st.ages.set slot.val n)[j.val]?=some v at hit
  rw [List.getElem?_set] at hit
  by_cases same : j=slot
  · subst j
    have inside : slot.val<st.ages.length := bound
    simp [inside] at hit
    subst v
    apply number_of _ _ _ fit
    intro i
    exact congrFun ((StoreFrame.cursor bs cs slot).get_put (state.get f) (fun i => n.testBit i.val)) i
  · have ne : slot.val≠j.val := fun eq => same (Fin.ext eq.symm)
    simp [ne] at hit
    have keep : (StoreFrame.cursor bs cs j).get
        ((StoreFrame.cursor bs cs slot).put (state.get f) (fun i => n.testBit i.val)) =
        (StoreFrame.cursor bs cs j).get (state.get f) := by
      funext i; simp [Layout.get,Layout.put,StoreFrame.cursor_sep bs cs same i]
    exact (congrArg (fun val : Frame 32 => (bits val).toNat) keep).trans (rep.slot j v hit)

theorem moved_off (state : Layout (StoreFrame.size bs cs) m) (selector n : Nat) (f : Frame m)
    (j : Fin m) (outside : (state.inside (StoreFrame.ageFile bs cs)).localPin j=none) :
    moved state selector n f j=f j := by
  unfold moved
  split
  · simp only [StoreFrame.cursorAge,StoreFrame.cursor,Layout.inside_put]
    cases row : state.localPin j with
    | none => simp [Layout.put,row]
    | some r =>
      have off : (StoreFrame.ageFile bs cs).localPin r=none := by
        simpa [Layout.inside,row] using outside
      simp [Layout.put,row,off,Layout.get,state.pin_read j r row]
  · rfl

end RegScript.NanoBase.WalkBank
