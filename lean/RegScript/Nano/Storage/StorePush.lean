import RegScript.Nano.Storage.StoreRegister

namespace RegScript.NanoBase.WalkBank
open OperandFrame ControlBranch ReleaseMachine

def rows (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs) (used : Nat) :=
  (liveAges cs used).map (fun i => state.inside (b.slots i))

/-- The count word, slot order and live marker produced by a push. -/
def placed (count : Layout 64 m) (src : Layout Width m) (rs : List (Layout Width m)) (used : Nat) (f : Frame m) : Option (Frame m) :=
  match rs with
  | [] => none
  | head::tail => some (count.put (fun j => if j=head.pin live then true else shifted src (head::tail) f j)
      (fun i => used.testBit i.val))

private theorem word (p : Fin k → Fin m) (cap : Nat) (next : Nat → Plan m) (f : Frame m) :
    eval (.word p cap next) f=if number f p≤cap then eval (next (number f p)) f else none := rfl

private theorem source_append (a : Plan m) (b : Body m) (f : Frame m) :
    eval ((Plan.action .skip).seq (a.seq (.action b))) f=(eval a f).bind (run b) := rfl

private theorem set_count (l : Layout 64 m) (v : Nat) (f : Frame m) :
    run (setWord l v) f=some (l.put f (fun i => v.testBit i.val)) := by
  rw [setWord,Layout.link_eq,Product.constant_eq]; rfl

theorem commit (count : Layout 64 m) (src : Layout Width m) (rs : List (Layout Width m)) (used : Nat) (f : Frame m)
    (off : (src::rs).Pairwise before) :
    eval (match rs with
      | [] => (.action .reject : Plan m)
      | head::tail => (Plan.action .skip).seq ((insertPlan src head tail).seq (.action (setWord count used)))) f=placed count src rs used f := by
  cases rs with
  | nil => rfl
  | cons h t =>
    rw [source_append,insertPlan_eq,insert_eq _ _ _ _ off,Option.bind_some,set_count]
    rfl

private theorem room_eq (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (src : Layout Width m) (count len cap : Nat) (f : Frame m) (within : 0<cap ∧ cap≤cs)
    (capacity : number f (fun i => state.pin (b.capacity i))=cap) (off : (src::rows state b (count+1)).Pairwise before) :
    eval (roomFor state b src count len false fun _ => .skip) f=
      if count<cap then placed (state.inside b.count) src (rows state b (count+1)) (count+1) f else none := by
  rw [roomFor,word,capacity,if_pos within.2]
  by_cases fits : count<cap
  · have success : ¬(cap=0 ∨ count>cap ∨ (!false && count=cap)) := by simp; omega
    rw [if_neg success,if_pos fits,Nat.min_eq_left fits]
    exact commit _ _ _ _ _ off
  · have fail : cap=0 ∨ count>cap ∨ (!false && count=cap) := by simp; omega
    rw [if_pos fail,if_neg fits]; rfl

/-- The real stack-write arm uses the release acceptance rules for a
bank with a valid descriptor. On acceptance its count and shifted rows
are specified for the entire physical caller frame. -/
theorem push_eq (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (src : Layout Width m) (count : Nat) (desc : BankStorage.Shape) (f : Frame m)
    (capacity : number f (fun i => state.pin (b.capacity i))=desc.capacity)
    (shapeWidth : number f (fun i => state.pin (b.width i))=desc.width)
    (variableBit : f (state.pin b.variableWidth)=desc.isVariable)
    (room : 0<desc.capacity ∧ desc.capacity≤cs ∧ desc.width≤520)
    (off : (src::rows state b (count+1)).Pairwise before) :
    eval (push state b src count false fun _ => .skip) f=
      if desc.accepts (valueOf src f) && count<desc.capacity then
        placed (state.inside b.count) src (rows state b (count+1)) (count+1) f else none := by
  rw [push,word,value_length]
  let len := (valueOf src f).length
  by_cases small : len≤520
  · rw [if_pos small,word,shapeWidth,if_pos room.2.2]
    by_cases wide : len>desc.width
    · rw [if_pos wide]
      have reject : desc.accepts (valueOf src f)=false := by simp [BankStorage.Shape.accepts,show ¬(valueOf src f).length≤desc.width from by omega]
      rw [reject]; rfl
    · rw [if_neg wide]
      have fit : (valueOf src f).length≤desc.width := Nat.le_of_not_gt wide
      have ready := room_eq state b src count len desc.capacity f ⟨room.1,room.2.1⟩ capacity off
      by_cases full : len=desc.width
      · rw [if_pos full]; apply ready.trans
        simp [BankStorage.Shape.accepts,show (valueOf src f).length=desc.width from full]
      · rw [if_neg full]
        change (if f (state.pin b.variableWidth) then eval _ f else none)=_
        rw [variableBit,ready]
        cases enabled : desc.isVariable <;> simp [BankStorage.Shape.accepts,fit,show (valueOf src f).length≠desc.width from full,enabled]
  · rw [if_neg small]
    have reject : desc.accepts (valueOf src f)=false := by simp [BankStorage.Shape.accepts,show ¬(valueOf src f).length≤desc.width from by omega]
    rw [reject]; rfl

end RegScript.NanoBase.WalkBank
