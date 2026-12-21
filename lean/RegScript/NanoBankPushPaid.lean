import RegScript.Nano.Storage.StorePush

namespace RegScript.NanoBase.WalkBank
open OperandFrame ControlBranch ReleaseMachine

private theorem word (pins : Fin k → Fin m) (cap : Nat) (next : Nat → Plan m) (f : Frame m) :
    eval (.word pins cap next) f=if number f pins≤cap then eval (next (number f pins)) f else none := rfl

private theorem publish (count : Layout 64 m) (src : Layout Width m) (rs : List (Layout Width m)) (used : Nat)
    (fee : Body m) (f : Frame m) (off : (src::rs).Pairwise before) :
    eval (match rs with
      | [] => (.action .reject : Plan m)
      | head::tail => (Plan.action fee).seq ((insertPlan src head tail).seq (.action (setWord count used)))) f=
      (run fee f).bind (placed count src rs used) := by
  cases rs with
  | nil => cases run fee f <;> rfl
  | cons head tail =>
    change (run fee f).bind (eval ((insertPlan src head tail).seq (.action (setWord count used)))) = _
    cases paid : run fee f with
    | none => rfl
    | some mid => exact commit count src (head::tail) used mid off

private theorem roomPaid (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (src : Layout Width m) (count len cap : Nat) (overwrite : Bool) (fee : Nat → Body m) (f : Frame m)
    (room : 0<cap ∧ cap≤cs) (valid : count≤cap)
    (capacity : number f (fun i => state.pin (b.capacity i))=cap)
    (off : (src::rows state b (min (count+1) cap)).Pairwise before) :
    eval (roomFor state b src count len overwrite fee) f=
      if overwrite || count<cap then
        (run (fee (VM.units len)) f).bind (placed (state.inside b.count) src (rows state b (min (count+1) cap)) (min (count+1) cap))
      else none := by
  rw [roomFor,word,capacity,if_pos room.2]
  have paid : eval (storePush state b src (min (count+1) cap) len fee) f=
      (run (fee (VM.units len)) f).bind (placed (state.inside b.count) src (rows state b (min (count+1) cap)) (min (count+1) cap)) :=
    publish (state.inside b.count) src _ _ (fee (VM.units len)) f off
  have pos : cap≠0 := by omega
  have range : ¬cap<count := by omega
  have same : (count=cap)↔¬count<cap := by omega
  cases overwrite <;> by_cases fits : count<cap <;> simp [fits,pos,range,same,paid] <;> rfl

/-- Width, overwrite policy and capacity select the live insertion span.
Pay for the copied value before touching rows, including at full capacity. -/
theorem pushPaid (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (src : Layout Width m) (count : Nat) (desc : BankStorage.Shape) (overwrite : Bool) (fee : Nat → Body m) (f : Frame m)
    (capacity : number f (fun i => state.pin (b.capacity i))=desc.capacity)
    (shapeWidth : number f (fun i => state.pin (b.width i))=desc.width)
    (variableBit : f (state.pin b.variableWidth)=desc.isVariable)
    (room : 0<desc.capacity ∧ desc.capacity≤cs ∧ desc.width≤520) (valid : count≤desc.capacity)
    (off : (src::rows state b (min (count+1) desc.capacity)).Pairwise before) :
    eval (push state b src count overwrite fee) f=
      if desc.accepts (valueOf src f) && (overwrite || count<desc.capacity) then
        (run (fee (VM.units (valueOf src f).length)) f).bind (placed (state.inside b.count) src
          (rows state b (min (count+1) desc.capacity)) (min (count+1) desc.capacity))
      else none := by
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
      have ready := roomPaid state b src count len desc.capacity overwrite fee f ⟨room.1,room.2.1⟩ valid capacity off
      by_cases full : len=desc.width
      · rw [if_pos full]; apply ready.trans
        simp [BankStorage.Shape.accepts,show (valueOf src f).length=desc.width from full,full]
      · rw [if_neg full]
        change (if f (state.pin b.variableWidth) then eval _ f else none)=_
        rw [variableBit,ready]
        cases enabled : desc.isVariable <;> simp [BankStorage.Shape.accepts,fit,show (valueOf src f).length≠desc.width from full,enabled] <;> rfl
  · rw [if_neg small]
    have reject : desc.accepts (valueOf src f)=false := by simp [BankStorage.Shape.accepts,show ¬(valueOf src f).length≤desc.width from by omega]
    rw [reject]; rfl

end RegScript.NanoBase.WalkBank
