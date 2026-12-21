import RegScript.Nano.Meter.Fee
import RegScript.Nano.Walk.Bank
import RegScript.Nano.Storage.CheckedLoad
import RegScript.Nano.Arithmetic.Call

namespace RegScript.NanoBase.WalkValue
open OperandFrame ControlBranch

def fail : Plan m := .action .reject

def route (state : Layout n m) (k : α → Plan m) : Route n α → Plan m
  | .reject => fail
  | .send q => k q
  | .branch i yes no => .branch (state.pin i) (route state k yes) (route state k no)
  | .index _ p cap next => if cap=0 then fail else .word (fun i => state.pin (p i)) (cap-1) (fun v => route state k (next v))

theorem route_eq (state : Layout n m) (k : α → Plan m) (r : Route n α) (f : Frame m) :
    eval (route state k r) f = (r.eval (state.get f)).bind (fun q => eval (k q) f) := by
  induction r with
  | reject => rfl
  | send q => rfl
  | branch i a b ha hb => cases h : f (state.pin i) <;> simp [route,eval,Route.eval,Layout.get,h,ha,hb]
  | index w p cap next ih =>
    cases cap with
    | zero => simp [route,Route.eval,fail,eval,run]
    | succ cap =>
      simp only [route,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,eval,Route.eval]
      let v := number (state.get f) p
      change (if v≤cap then eval _ f else none) = (if v<cap+1 then _ else none).bind _
      by_cases ok : v≤cap
      · rw [if_pos ok,if_pos (by omega),ih]; rfl
      · simp [ok,show ¬v<cap+1 by omega]

def source (state : Layout (StoreFrame.size bs cs) m) (scratch : Layout Width m)
    (short : 8≤bs) (fee : Fee m) (tag : Nat) (next : Plan m) :=
  let input := (ArithmeticCall.args bs cs short).left
  route state (fun q => (fee.plan q.2.toNat).seq
    ((state.loadPlan scratch q.1).seq next)) (selector input tag)

def withBank (state : Layout (StoreFrame.size bs cs) m) (id : Fin bs)
    (next : BankRegion (StoreFrame.size bs cs) cs → Nat → Plan m) : Plan m :=
  let b := StoreFrame.bank id cs
  .branch (state.pin b.present) (.word (state.inside b.count).pin cs (next b)) fail

def write (state : Layout (StoreFrame.size bs cs) m) (scratch : Layout Width m) (stack : 0<bs) (dst : Nat) : Plan m :=
  if reg : dst<15 then scratch.loadPlan (state.inside ((StoreFrame.store bs cs).register ⟨dst,reg⟩)) (fun i => .pin i)
  else if dst=15 then withBank state ⟨0,by omega⟩ fun b count =>
    WalkBank.push state b scratch count false (fun _ => .skip)
  else fail

end RegScript.NanoBase.WalkValue
